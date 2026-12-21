use cubecl::prelude::*;
use cubecl::server::Handle;

use super::{ops::*, CacheLevelGpu, GpuSearchContext};
use crate::{
    expr::{ok_after_keyword, ok_before_keyword},
    params::{MatcherConfig, Num},
    search::{Cache, HashSetCache},
};

impl GpuSearchContext {
    pub(super) fn prepare_cache_level_meta(&mut self, cache: &Cache, level: usize) {
        let exprs = &cache[level].exprs;
        let count = exprs.len();
        let global_base = self.flat_cache.len() as u32;

        if count == 0 {
            self.cache_levels[level] = Some(CacheLevelGpu {
                count: 0,
                global_id_base: global_base,
                out_dims_base: 0,
                num_buckets: 0,
                num_scan_buckets: 0,
                out0_hash_mask: 0,
                meta: self.client.empty(std::mem::size_of::<u32>()),
                var_counts: self.client.empty(std::mem::size_of::<u64>()),
                bkt_out0: self.client.empty(std::mem::size_of::<Num>()),
                bkt_ranges: self.client.empty(std::mem::size_of::<u64>()),
                scan_bkt_out0: self.client.empty(std::mem::size_of::<Num>()),
                scan_bkt_ranges: self.client.empty(std::mem::size_of::<u64>()),
                out0_hash: self.client.empty(std::mem::size_of::<u64>()),
            });
            return;
        }

        let mut order: Vec<usize> = (0..count).collect();
        if GPU_BUCKETING && !exprs.windows(2).all(|w| w[0].output[0] <= w[1].output[0]) {
            order.sort_by_key(|&idx| exprs[idx].output[0]);
        }

        let mut meta = Vec::with_capacity(count);
        let mut var_counts = Vec::with_capacity(count);
        let mut bkt_out0 = Vec::new();
        let mut bkt_ranges: Vec<u64> = Vec::new();

        for (new_idx, &orig_idx) in order.iter().enumerate() {
            let e = &exprs[orig_idx];
            self.flat_cache.push((level, orig_idx));

            let vc_packed = pack_var_counts_host(&e.var_count);
            meta.push(pack_meta_host(
                e.prec(),
                e.op_idx.raw(),
                e.is_literal(),
                ok_before_keyword(e),
                ok_after_keyword(e),
                level,
                vc_packed,
            ));
            // Skipped when SINGLE_VAR: counts ride in meta (see
            // META_VC_SHIFT) and the uploaded buffer is a dummy word.
            if !SINGLE_VAR {
                var_counts.push(vc_packed);
            }

            if GPU_BUCKETING {
                let out0 = e.output[0];
                if let Some(&last_o) = bkt_out0.last() {
                    if last_o == out0 {
                        *bkt_ranges.last_mut().unwrap() += pack_bkt_range_host(0, 1);
                        continue;
                    }
                }
                bkt_out0.push(out0);
                bkt_ranges.push(pack_bkt_range_host(new_idx, 1));
            }
        }

        if !GPU_BUCKETING {
            self.cache_levels[level] = Some(CacheLevelGpu {
                count,
                global_id_base: global_base,
                out_dims_base: 0,
                num_buckets: 0,
                num_scan_buckets: 0,
                out0_hash_mask: 0,
                meta: self.client.create_from_slice(u32::as_bytes(&meta)),
                var_counts: if SINGLE_VAR {
                    self.client.create_from_slice(u64::as_bytes(&[0u64]))
                } else {
                    self.client.create_from_slice(u64::as_bytes(&var_counts))
                },
                bkt_out0: self.client.empty(std::mem::size_of::<Num>()),
                bkt_ranges: self.client.empty(std::mem::size_of::<u64>()),
                scan_bkt_out0: self.client.empty(std::mem::size_of::<Num>()),
                scan_bkt_ranges: self.client.empty(std::mem::size_of::<u64>()),
                out0_hash: self.client.empty(std::mem::size_of::<u64>()),
            });
            return;
        }

        let mut scan_bkt_out0 = Vec::with_capacity(bkt_out0.len());
        let mut scan_bkt_ranges = Vec::with_capacity(bkt_ranges.len());
        for (&out0, &r64) in bkt_out0.iter().zip(bkt_ranges.iter()) {
            let mut cur = r64 as u32 as usize;
            let mut rem = (r64 >> 32) as usize;
            while rem > MAX_SCAN_BKT_LEN {
                scan_bkt_out0.push(out0);
                scan_bkt_ranges.push(pack_bkt_range_host(cur, MAX_SCAN_BKT_LEN as u64));
                cur += MAX_SCAN_BKT_LEN;
                rem -= MAX_SCAN_BKT_LEN;
            }
            scan_bkt_out0.push(out0);
            scan_bkt_ranges.push(pack_bkt_range_host(cur, rem as u64));
        }

        let num_scan_buckets = scan_bkt_out0.len();
        let (num_buckets, hash_mask, bkt_out0_h, bkt_ranges_h, out0_hash_h) =
            if MatcherConfig::EXACT_GOAL {
                let nb = bkt_out0.len();
                // Packed-u64 slots (layout in ops.rs): load <= 1/8.
                let hash_cap = nb.saturating_mul(8).max(16).next_power_of_two();
                let mask = (hash_cap - 1) as u32;
                let mut out0_hash = vec![OUT0_HASH_EMPTY; hash_cap];
                for (b_idx, &out0) in bkt_out0.iter().enumerate() {
                    let fp = out0_fingerprint_host(out0);
                    let mut pos = (fmix32_host(fp) as usize) & (mask as usize);
                    while out0_hash[pos] != OUT0_HASH_EMPTY {
                        pos = (pos + 1) & (mask as usize);
                    }
                    out0_hash[pos] = pack_out0_hash_slot_host(b_idx, fp);
                }
                (
                    nb,
                    mask,
                    self.client.create_from_slice(Num::as_bytes(&bkt_out0)),
                    self.client.create_from_slice(u64::as_bytes(&bkt_ranges)),
                    self.client.create_from_slice(u64::as_bytes(&out0_hash)),
                )
            } else {
                (
                    0,
                    0,
                    self.client.empty(std::mem::size_of::<Num>()),
                    self.client.empty(std::mem::size_of::<u64>()),
                    self.client.empty(std::mem::size_of::<u64>()),
                )
            };

        self.cache_levels[level] = Some(CacheLevelGpu {
            count,
            global_id_base: global_base,
            out_dims_base: 0,
            num_buckets,
            num_scan_buckets,
            out0_hash_mask: hash_mask,
            meta: self.client.create_from_slice(u32::as_bytes(&meta)),
            var_counts: if SINGLE_VAR {
                self.client.create_from_slice(u64::as_bytes(&[0u64]))
            } else {
                self.client.create_from_slice(u64::as_bytes(&var_counts))
            },
            bkt_out0: bkt_out0_h,
            bkt_ranges: bkt_ranges_h,
            scan_bkt_out0: self.client.create_from_slice(Num::as_bytes(&scan_bkt_out0)),
            scan_bkt_ranges: self
                .client
                .create_from_slice(u64::as_bytes(&scan_bkt_ranges)),
            out0_hash: out0_hash_h,
        });
    }

    pub(super) fn rebuild_cache_out_dims(&mut self, cache: &Cache) {
        let total_elems = self.flat_cache.len() * GOAL_LEN;
        let mut all_dims = vec![0 as Num; total_elems.max(1)];
        let mut lvl_info = vec![0u64; MAX_GPU_LEVELS * 2];

        let mut offset = 0usize;
        for lvl in 1..cache.len().min(MAX_GPU_LEVELS) {
            let Some(cl) = self.cache_levels[lvl].as_mut() else {
                continue;
            };
            cl.out_dims_base = offset;
            lvl_info[lvl * 2] = offset as u64;
            lvl_info[lvl * 2 + 1] = cl.count as u64;
            if cl.count > 0 {
                let gbase = cl.global_id_base as usize;
                for new_idx in 0..cl.count {
                    let (_, orig_idx) = self.flat_cache[gbase + new_idx];
                    let out = &cache[lvl].exprs[orig_idx].output;
                    for d in 0..GOAL_LEN {
                        all_dims[offset + d * cl.count + new_idx] = out[d];
                    }
                }
                offset += cl.count * GOAL_LEN;
            }
        }

        let had_real_buf = self.all_cache_out_dims.size() > std::mem::size_of::<Num>() as u64;
        self.all_cache_out_dims = self.dummy_num.clone();
        self.d_cache_lvl_info = self.dummy_num.clone();
        if had_real_buf {
            let _ = self.client.memory_cleanup();
        }

        self.all_cache_out_dims = self.client.create_from_slice(Num::as_bytes(&all_dims));
        self.d_cache_lvl_info = self.client.create_from_slice(u64::as_bytes(&lvl_info));
    }

    pub fn upload_cache_level(&mut self, cache: &Cache, level: usize) -> Result<(), String> {
        if level >= MAX_GPU_LEVELS {
            return Err("Level exceeds MAX_GPU_LEVELS".into());
        }
        self.prepare_cache_level_meta(cache, level);
        self.rebuild_cache_out_dims(cache);
        Ok(())
    }

    pub fn upload_global_hash(
        &mut self,
        cache: &Cache,
        _hashset_cache: &HashSetCache,
    ) -> Result<(), String> {
        // One slot per uploaded cache expression, walked via flat_cache
        // (the (level, orig_idx) list in GPU order). Each slot stores
        // prec + flat gid so the device can fully verify a hit against
        // that expression (see `is_pruned_by_global_hash`). Indexing
        // every cached duplicate is at least as strong as indexing only
        // hashset winners: a duplicate with the same output and
        // prec >= the candidate's dominates it, as in the CPU prune.
        let n_entries = self.flat_cache.len();
        let cap = (n_entries * 2).max(16).next_power_of_two();
        let mask = (cap - 1) as u32;
        let mut slots = vec![GLOBAL_HASH_EMPTY; cap * HASH_SLOT_WORDS];

        let bloom_words = n_entries.next_power_of_two().min(BLOOM_MAX_WORDS);
        let bloom_word_mask = (bloom_words - 1) as u32;
        let mut bloom = vec![0u32; bloom_words];

        for (gid, &(lvl, orig_idx)) in self.flat_cache.iter().enumerate() {
            let expr = &cache[lvl].exprs[orig_idx];
            let h = gpu_hash_vec64_host(&*expr.output);
            let w_idx = (h as usize) & (bloom_word_mask as usize);
            let b1 = ((h >> BLOOM_SHIFT_1) as u32) & BLOOM_BIT_MASK;
            let b2 = ((h >> BLOOM_SHIFT_2) as u32) & BLOOM_BIT_MASK;
            bloom[w_idx] |= (1u32 << b1) | (1u32 << b2);

            // Linear probe on word 0 (empty == GLOBAL_HASH_EMPTY). A
            // stored hash equal to the sentinel (probability 2^-64 per
            // entry) would be indistinguishable from empty and may be
            // overwritten; that only loses one pruning entry.
            let mut pos = (h as usize) & (mask as usize);
            while slots[pos * HASH_SLOT_WORDS] != GLOBAL_HASH_EMPTY {
                pos = (pos + 1) & (mask as usize);
            }
            slots[pos * HASH_SLOT_WORDS] = h;
            slots[pos * HASH_SLOT_WORDS + 1] = pack_global_hash_word1_host(expr.prec(), gid as u64);
        }

        let had_real_buf =
            self.d_global_hash.size() > (HASH_SLOT_WORDS * std::mem::size_of::<u64>()) as u64;
        self.d_hash_bloom = self.dummy_num.clone();
        self.d_global_hash = self.dummy_num.clone();
        if had_real_buf {
            let _ = self.client.memory_cleanup();
        }

        self.global_hash_mask = mask;
        self.bloom_word_mask = bloom_word_mask;
        self.d_hash_bloom = self.client.create_from_slice(u32::as_bytes(&bloom));
        self.d_global_hash = self.client.create_from_slice(u64::as_bytes(&slots));
        Ok(())
    }

    pub(super) fn src_args(
        &self,
        is_root: bool,
        lvl_or_len: usize,
    ) -> (Handle, Handle, Handle, usize, usize, u32) {
        if is_root {
            let cl = self.cache_levels[lvl_or_len].as_ref().unwrap();
            (
                self.dummy_num.clone(),
                cl.meta.clone(),
                cl.var_counts.clone(),
                cl.out_dims_base,
                cl.count,
                cl.global_id_base,
            )
        } else {
            let fl = self.frontiers[lvl_or_len].as_ref().unwrap();
            (
                fl.out_dims.clone(),
                fl.meta.clone(),
                fl.var_counts.clone(),
                0usize,
                fl.cap,
                0u32,
            )
        }
    }

    pub(super) fn sync_frontier_count(&mut self, lvl: usize) -> Result<(), String> {
        let (d_count, cap) = match self.frontiers[lvl].as_ref() {
            Some(fl) => (fl.d_count.clone(), fl.cap),
            None => return Ok(()),
        };
        let raw = self.read_u32(&d_count)? as usize;
        let val = raw.min(cap);
        let fl_mut = self.frontiers[lvl].as_mut().unwrap();
        fl_mut.h_count = val;
        fl_mut.h_upper = val as u64;
        // Exact only if the device counter did not exceed cap (it
        // cannot by construction; clamped overflow would lose items
        // past cap device-side, so stay inexact and re-sync later).
        fl_mut.exact = raw <= cap;
        Ok(())
    }

    pub(super) fn ensure_frontier_space(
        &mut self,
        lvl: usize,
        min_needed: u64,
    ) -> Result<(), String> {
        let (cap, upper, threshold, exact) = {
            let fl = self.frontiers[lvl].as_ref().unwrap();
            (fl.cap as u64, fl.h_upper, fl.flush_threshold, fl.exact)
        };
        if exact {
            // h_upper == h_count == device count: decide flush without
            // a redundant readback (flush's own sync is skipped too).
            if upper + min_needed > cap || upper >= threshold as u64 {
                self.flush_frontier_level(lvl)?;
            }
            return Ok(());
        }
        if upper + min_needed > cap || upper >= threshold as u64 {
            self.sync_frontier_count(lvl)?;
            let count = self.frontiers[lvl].as_ref().unwrap().h_count;
            if (count as u64) + min_needed > cap || count >= threshold {
                self.flush_frontier_level(lvl)?;
            }
        }
        Ok(())
    }

    pub(super) fn reset_frontier_count(&mut self, lvl: usize) {
        if let Some(fl) = self.frontiers[lvl].as_mut() {
            fl.h_count = 0;
            fl.h_upper = 0;
            fl.exact = true;
            let dc = fl.d_count.clone();
            self.zero_u32(&dc);
        }
    }
}
