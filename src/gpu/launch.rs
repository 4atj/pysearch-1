use cubecl::prelude::*;
use cubecl::server::Handle;

use super::{kernels::*, ops::*, GpuSearchContext, MAX_GRID_X};
use crate::params::{Num, MAX_LENGTH};

const MAX_PAIRS_PER_BATCH: u64 = 67_108_864;
const MIN_ASYNC_PAIRS: u64 = 1_024;
const DIRECT_SAFE_PAIR_MIN: u64 = 16_384;
const MASK_CHUNK_BITS: u32 = 16;
const BSCAN_MIN_GRID_X: u64 = 256;
const BSCAN_MAX_GRID_Y: usize = 256;
const BATCH_SCALE_FIT: f64 = 0.90;
const BATCH_SCALE_SHRINK: f64 = 0.85;

#[inline]
fn next_mask_chunk(rem: &mut u64, max_bits: u32) -> u64 {
    let mut chunk = 0u64;
    let mut count = 0u32;
    while *rem != 0 && count < max_bits {
        let bit = *rem & rem.wrapping_neg();
        chunk |= bit;
        *rem ^= bit;
        count += 1;
    }
    chunk
}

impl GpuSearchContext {
    pub(super) fn launch_bin_leaf(
        &self,
        is_root: bool,
        swap_oi: bool,
        outer_lvl_or_len: usize,
        outer_count: usize,
        inner_lvl: usize,
        target_len: usize,
        op_len: usize,
        do_unary_leaf2: bool,
    ) {
        let inner = self.cache_levels[inner_lvl].as_ref().unwrap();
        if outer_count == 0 || inner.count == 0 {
            return;
        }
        let leaf_mask = self.op_mask(op_len, target_len, true, false);
        let bs_mask = self.op_mask(op_len, target_len, true, true);
        if leaf_mask == 0 && bs_mask == 0 {
            return;
        }

        let (o_dims, o_meta, o_vc, o_base, o_stride, o_gbase) =
            self.src_args(is_root, outer_lvl_or_len);
        let addr =
            self.addr_type_for(&[&self.all_cache_out_dims, &o_dims, &self.d_frontier_traces]);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);

        if GPU_BUCKETING && leaf_mask != 0 {
            let flags =
                pack_kernel_flags(is_root, swap_oi, do_unary_leaf2, false, self.goal_is_binary);
            unsafe {
                k_bin_leaf_fast::launch_unchecked(
                    &self.client,
                    Self::grid_1d(outer_count as u64),
                    dim,
                    addr,
                    leaf_mask,
                    self.unary_all_mask,
                    self.unary_leaf_mask,
                    flags,
                    (outer_lvl_or_len + 1) as u32,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&o_dims),
                    Self::buf::<u32>(&o_meta),
                    Self::buf::<u64>(&o_vc),
                    outer_lvl_or_len as u32,
                    o_base,
                    o_stride,
                    outer_count,
                    o_gbase,
                    inner_lvl as u32,
                    inner.out_dims_base,
                    inner.count,
                    Self::buf::<u32>(&inner.meta),
                    Self::buf::<u64>(&inner.var_counts),
                    inner.global_id_base,
                    Self::buf::<Num>(&inner.bkt_out0),
                    Self::buf::<u64>(&inner.bkt_ranges),
                    Self::buf::<u32>(&inner.out0_hash),
                    inner.num_buckets,
                    inner.out0_hash_mask,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
        }

        if bs_mask == 0 {
            return;
        }

        let gx = (outer_count as u64)
            .div_ceil(BLOCK_SIZE as u64)
            .clamp(1, MAX_GRID_X as u64) as u32;
        let scan_flags = pack_kernel_flags(is_root, swap_oi, false, false, false);

        if GPU_BUCKETING {
            let n_bkts = inner.num_scan_buckets;
            let mut gy = 1u32;
            let mut bkts_per_y = n_bkts;
            if (gx as u64) < BSCAN_MIN_GRID_X && n_bkts > BLOCK_SIZE {
                gy = BSCAN_MAX_GRID_Y.min(n_bkts.div_ceil(BLOCK_SIZE)) as u32;
                bkts_per_y = n_bkts.div_ceil(gy as usize);
            }

            let mut rem = bs_mask;
            while rem != 0 {
                let chunk_mask = next_mask_chunk(&mut rem, MASK_CHUNK_BITS);
                unsafe {
                    k_bin_leaf_bucket_scan::launch_unchecked(
                        &self.client,
                        CubeCount::Static(gx, gy, 1),
                        dim,
                        addr,
                        chunk_mask,
                        scan_flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<Num>(&o_dims),
                        Self::buf::<u32>(&o_meta),
                        Self::buf::<u64>(&o_vc),
                        outer_lvl_or_len as u32,
                        o_base,
                        o_stride,
                        outer_count,
                        o_gbase,
                        inner_lvl as u32,
                        inner.out_dims_base,
                        inner.count,
                        Self::buf::<u32>(&inner.meta),
                        Self::buf::<u64>(&inner.var_counts),
                        inner.global_id_base,
                        Self::buf::<Num>(&inner.scan_bkt_out0),
                        Self::buf::<u64>(&inner.scan_bkt_ranges),
                        n_bkts,
                        bkts_per_y,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                }
            }
        } else {
            let inner_cnt = inner.count;
            let mut gy = 1u32;
            let mut items_per_y = inner_cnt;
            if (gx as u64) < BSCAN_MIN_GRID_X && inner_cnt > BLOCK_SIZE {
                gy = BSCAN_MAX_GRID_Y.min(inner_cnt.div_ceil(BLOCK_SIZE)) as u32;
                items_per_y = inner_cnt.div_ceil(gy as usize);
            }

            let mut rem = bs_mask;
            while rem != 0 {
                let chunk_mask = next_mask_chunk(&mut rem, MASK_CHUNK_BITS);
                unsafe {
                    k_bin_leaf_flat::launch_unchecked(
                        &self.client,
                        CubeCount::Static(gx, gy, 1),
                        dim,
                        addr,
                        chunk_mask,
                        scan_flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<Num>(&o_dims),
                        Self::buf::<u32>(&o_meta),
                        Self::buf::<u64>(&o_vc),
                        outer_lvl_or_len as u32,
                        o_base,
                        o_stride,
                        outer_count,
                        o_gbase,
                        inner_lvl as u32,
                        inner.out_dims_base,
                        inner.count,
                        Self::buf::<u32>(&inner.meta),
                        Self::buf::<u64>(&inner.var_counts),
                        inner.global_id_base,
                        items_per_y,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                }
            }
        }
    }

    fn next_pair_batch(
        l_pos: usize,
        left_count: usize,
        r_pos: usize,
        r_count: usize,
        target_pairs: u64,
    ) -> (usize, usize) {
        let rem_r = r_count - r_pos;
        if r_pos == 0 {
            let rem_pairs = (left_count - l_pos) as u64 * r_count as u64;
            if rem_pairs <= target_pairs {
                (left_count - l_pos, r_count)
            } else if r_count as u64 > target_pairs {
                (1, target_pairs as usize)
            } else {
                let bl = ((left_count - l_pos) as u64)
                    .min(target_pairs / r_count as u64)
                    .max(1) as usize;
                (bl, r_count)
            }
        } else {
            (1, rem_r.min(target_pairs as usize))
        }
    }

    fn launch_bin_preleaf_unary(
        &self,
        is_root: bool,
        left_lvl_or_len: usize,
        left_count: usize,
        right_lvl: usize,
        target_len: usize,
        op_len: usize,
    ) {
        let right = self.cache_levels[right_lvl].as_ref().unwrap();
        let op_mask = self.op_mask(op_len, target_len, false, false);
        if left_count == 0 || right.count == 0 || op_mask == 0 {
            return;
        }
        let (l_dims, l_meta, l_vc, l_base, l_stride, l_gbase) =
            self.src_args(is_root, left_lvl_or_len);
        let addr =
            self.addr_type_for(&[&self.all_cache_out_dims, &l_dims, &self.d_frontier_traces]);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);
        let flags = pack_kernel_flags(is_root, false, false, false, self.goal_is_binary);

        let (mut l_pos, mut r_pos) = (0usize, 0usize);
        while l_pos < left_count {
            let (batch_l, batch_r) =
                Self::next_pair_batch(l_pos, left_count, r_pos, right.count, MAX_PAIRS_PER_BATCH);
            unsafe {
                k_bin_preleaf_unary::launch_unchecked(
                    &self.client,
                    Self::grid_1d(batch_l as u64 * batch_r as u64),
                    dim,
                    addr,
                    op_mask,
                    self.unary_leaf_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&l_dims),
                    Self::buf::<u32>(&l_meta),
                    Self::buf::<u64>(&l_vc),
                    left_lvl_or_len as u32,
                    l_base,
                    l_stride,
                    l_pos,
                    batch_l,
                    l_gbase,
                    right.out_dims_base,
                    right.count,
                    Self::buf::<u32>(&right.meta),
                    Self::buf::<u64>(&right.var_counts),
                    r_pos,
                    batch_r,
                    right.global_id_base,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
            r_pos += batch_r;
            if r_pos >= right.count {
                r_pos = 0;
                l_pos += batch_l;
            }
        }
    }

    pub(super) fn emit_bin_nonleaf_batched(
        &mut self,
        is_root: bool,
        left_lvl_or_len: usize,
        left_count: usize,
        right_lvl: usize,
        target_len: usize,
        op_len: usize,
    ) -> Result<(), String> {
        if target_len + 1 == MAX_LENGTH {
            self.launch_bin_preleaf_unary(
                is_root,
                left_lvl_or_len,
                left_count,
                right_lvl,
                target_len,
                op_len,
            );
            return Ok(());
        }

        let r_count = self.cache_levels[right_lvl].as_ref().unwrap().count;
        let op_mask = self.op_mask(op_len, target_len, false, false);
        let n_ops = op_mask.count_ones() as u64;
        if left_count == 0 || r_count == 0 || n_ops == 0 {
            return Ok(());
        }

        let max_fanout = n_ops * if is_root { 1 } else { 2 };
        let prune_by_hash = target_len + 3 <= MAX_LENGTH;

        let (mut l_pos, mut r_pos) = (0usize, 0usize);
        let mut cap_pairs = MAX_PAIRS_PER_BATCH;

        while l_pos < left_count {
            self.ensure_frontier_space(target_len, max_fanout)?;
            let (cap_u64, threshold, h_upper) = {
                let dst = self.frontiers[target_len].as_ref().unwrap();
                (dst.cap as u64, dst.flush_threshold, dst.h_upper)
            };
            let mut free_slots = cap_u64 - h_upper;
            let safe_pairs = free_slots / max_fanout;
            let rem_pairs =
                ((left_count - l_pos) as u64 - 1) * (r_count as u64) + (r_count - r_pos) as u64;

            if safe_pairs >= rem_pairs || safe_pairs >= DIRECT_SAFE_PAIR_MIN {
                let target_p = safe_pairs.min(MAX_PAIRS_PER_BATCH);
                let (batch_l, batch_r) =
                    Self::next_pair_batch(l_pos, left_count, r_pos, r_count, target_p);
                let worst_out = batch_l as u64 * batch_r as u64 * max_fanout;
                self.dispatch_bin_nonleaf_emit(
                    is_root,
                    op_mask,
                    prune_by_hash,
                    left_lvl_or_len,
                    l_pos,
                    batch_l,
                    right_lvl,
                    r_pos,
                    batch_r,
                    target_len,
                );
                self.frontiers[target_len].as_mut().unwrap().h_upper += worst_out;
                r_pos += batch_r;
                if r_pos >= r_count {
                    r_pos = 0;
                    l_pos += batch_l;
                }
                continue;
            }

            if h_upper >= threshold as u64 || free_slots < max_fanout * MIN_ASYNC_PAIRS {
                self.sync_frontier_count(target_len)?;
                let real_count = self.frontiers[target_len].as_ref().unwrap().h_count;
                if real_count >= threshold {
                    self.flush_frontier_level(target_len)?;
                    continue;
                }
                free_slots = cap_u64 - self.frontiers[target_len].as_ref().unwrap().h_upper;
                if free_slots / max_fanout >= DIRECT_SAFE_PAIR_MIN {
                    continue;
                }
            }

            let (mut batch_l, mut batch_r) = Self::next_pair_batch(
                l_pos,
                left_count,
                r_pos,
                r_count,
                cap_pairs.min(MAX_PAIRS_PER_BATCH),
            );

            let worst_out = batch_l as u64 * batch_r as u64 * max_fanout;
            if worst_out <= free_slots {
                self.dispatch_bin_nonleaf_emit(
                    is_root,
                    op_mask,
                    prune_by_hash,
                    left_lvl_or_len,
                    l_pos,
                    batch_l,
                    right_lvl,
                    r_pos,
                    batch_r,
                    target_len,
                );
                self.frontiers[target_len].as_mut().unwrap().h_upper += worst_out;
            } else {
                loop {
                    let total_pairs = batch_l as u64 * batch_r as u64;
                    let cand_count = self.dispatch_bin_nonleaf_count(
                        is_root,
                        op_mask,
                        left_lvl_or_len,
                        l_pos,
                        batch_l,
                        right_lvl,
                        r_pos,
                        batch_r,
                        target_len,
                    )?;
                    if cand_count == 0 {
                        break;
                    }
                    if cand_count as u64 <= free_slots {
                        self.dispatch_bin_nonleaf_emit(
                            is_root,
                            op_mask,
                            prune_by_hash,
                            left_lvl_or_len,
                            l_pos,
                            batch_l,
                            right_lvl,
                            r_pos,
                            batch_r,
                            target_len,
                        );
                        self.frontiers[target_len].as_mut().unwrap().h_upper += cand_count as u64;
                        let scale = (free_slots as f64 / cand_count as f64) * BATCH_SCALE_FIT;
                        cap_pairs =
                            ((total_pairs as f64 * scale) as u64).clamp(1, MAX_PAIRS_PER_BATCH);
                        break;
                    }

                    let ratio = (free_slots as f64 / cand_count as f64) * BATCH_SCALE_SHRINK;
                    cap_pairs = ((total_pairs as f64 * ratio) as u64).max(1);
                    if batch_l > 1 {
                        batch_l = ((batch_l as f64 * ratio) as usize).min(batch_l - 1).max(1);
                    } else {
                        batch_r = ((batch_r as f64 * ratio) as usize).min(batch_r - 1).max(1);
                    }
                }
            }

            r_pos += batch_r;
            if r_pos >= r_count {
                r_pos = 0;
                l_pos += batch_l;
            }
        }
        Ok(())
    }

    fn dispatch_bin_nonleaf_count(
        &self,
        is_root: bool,
        op_mask: u64,
        left_lvl_or_len: usize,
        l_pos: usize,
        batch_l: usize,
        right_lvl: usize,
        r_pos: usize,
        batch_r: usize,
        target_len: usize,
    ) -> Result<u32, String> {
        self.zero_u32(&self.d_cand_count);
        let (_, l_meta, l_vc, _, _, l_gbase) = self.src_args(is_root, left_lvl_or_len);
        let right = self.cache_levels[right_lvl].as_ref().unwrap();
        let addr = self.addr_type_for(&[&l_meta, &l_vc, &right.meta, &right.var_counts]);
        let flags = pack_kernel_flags(is_root, false, false, false, false);

        unsafe {
            k_bin_nonleaf_count::launch_unchecked(
                &self.client,
                Self::grid_1d(batch_l as u64 * batch_r as u64),
                CubeDim::new_1d(BLOCK_SIZE as u32),
                addr,
                op_mask,
                flags,
                Self::buf::<u32>(&l_meta),
                Self::buf::<u64>(&l_vc),
                l_pos,
                batch_l,
                l_gbase,
                Self::buf::<u32>(&right.meta),
                Self::buf::<u64>(&right.var_counts),
                r_pos,
                batch_r,
                right.global_id_base,
                target_len as u32,
                Self::buf::<u32>(&self.d_cand_count),
            );
        }
        self.read_u32(&self.d_cand_count)
    }

    fn dispatch_bin_nonleaf_emit(
        &self,
        is_root: bool,
        op_mask: u64,
        prune_by_hash: bool,
        left_lvl_or_len: usize,
        l_pos: usize,
        batch_l: usize,
        right_lvl: usize,
        r_pos: usize,
        batch_r: usize,
        target_len: usize,
    ) {
        let (l_dims, l_meta, l_vc, l_base, l_stride, l_gbase) =
            self.src_args(is_root, left_lvl_or_len);
        let right = self.cache_levels[right_lvl].as_ref().unwrap();
        let dst = self.frontiers[target_len].as_ref().unwrap();
        let addr = self.addr_type_for(&[
            &self.all_cache_out_dims,
            &l_dims,
            &dst.out_dims,
            &self.d_frontier_traces,
            &self.d_global_hash,
        ]);
        let cube_count = Self::grid_1d(batch_l as u64 * batch_r as u64);
        let cube_dim = CubeDim::new_1d(BLOCK_SIZE as u32);
        let flags = pack_kernel_flags(is_root, false, false, prune_by_hash, false);

        let mut rem = op_mask;
        while rem != 0 {
            let chunk_mask = next_mask_chunk(&mut rem, MASK_CHUNK_BITS);
            unsafe {
                k_bin_nonleaf_emit::launch_unchecked(
                    &self.client,
                    cube_count.clone(),
                    cube_dim,
                    addr,
                    chunk_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<u64>(&self.d_cache_lvl_info),
                    Self::buf::<u32>(&self.d_hash_bloom),
                    self.bloom_word_mask,
                    Self::buf::<u64>(&self.d_global_hash),
                    self.global_hash_mask,
                    Self::buf::<Num>(&l_dims),
                    Self::buf::<u32>(&l_meta),
                    Self::buf::<u64>(&l_vc),
                    left_lvl_or_len as u32,
                    l_base,
                    l_stride,
                    l_pos,
                    batch_l,
                    l_gbase,
                    right.out_dims_base,
                    right.count,
                    Self::buf::<u32>(&right.meta),
                    Self::buf::<u64>(&right.var_counts),
                    r_pos,
                    batch_r,
                    right.global_id_base,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<Num>(&dst.out_dims),
                    Self::buf::<u32>(&dst.meta),
                    Self::buf::<u64>(&dst.var_counts),
                    dst.cap,
                    Self::buf::<u32>(&dst.d_count),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    dst.trace_base,
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
        }
    }

    pub(super) fn emit_unary_batched(
        &mut self,
        is_root: bool,
        src_lvl_or_len: usize,
        src_count: usize,
        target_len: usize,
    ) -> Result<(), String> {
        if src_count == 0 || self.unary_all_mask == 0 {
            return Ok(());
        }
        let (s_dims, s_meta, s_vc, s_base, s_stride, s_gbase) =
            self.src_args(is_root, src_lvl_or_len);

        if target_len >= MAX_LENGTH - 1 {
            let two_step = target_len + 1 == MAX_LENGTH;
            if self.unary_leaf_mask == 0 {
                return Ok(());
            }
            let addr =
                self.addr_type_for(&[&self.all_cache_out_dims, &s_dims, &self.d_frontier_traces]);
            let flags = pack_kernel_flags(is_root, false, two_step, false, self.goal_is_binary);
            unsafe {
                k_unary_leaf::launch_unchecked(
                    &self.client,
                    Self::grid_1d(src_count as u64),
                    CubeDim::new_1d(BLOCK_SIZE as u32),
                    addr,
                    self.unary_all_mask,
                    self.unary_leaf_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&s_dims),
                    Self::buf::<u32>(&s_meta),
                    Self::buf::<u64>(&s_vc),
                    src_lvl_or_len as u32,
                    s_base,
                    s_stride,
                    src_count,
                    s_gbase,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
            return Ok(());
        }

        self.emit_frontier_unary_or_parens_batched(
            false,
            is_root,
            src_lvl_or_len,
            src_count,
            target_len,
            s_dims,
            s_meta,
            s_vc,
            s_base,
            s_stride,
            s_gbase,
        )
    }

    pub(super) fn emit_parens_batched(
        &mut self,
        is_root: bool,
        src_lvl_or_len: usize,
        src_count: usize,
        target_len: usize,
    ) -> Result<(), String> {
        if src_count == 0
            || target_len < 4
            || target_len > MAX_LENGTH
            || Self::is_leaf_parens(target_len)
        {
            return Ok(());
        }
        let (s_dims, s_meta, s_vc, s_base, s_stride, s_gbase) =
            self.src_args(is_root, src_lvl_or_len);

        if target_len + 1 == MAX_LENGTH {
            let addr =
                self.addr_type_for(&[&self.all_cache_out_dims, &s_dims, &self.d_frontier_traces]);
            let flags = pack_kernel_flags(is_root, false, false, false, self.goal_is_binary);
            unsafe {
                k_parens_unary_leaf::launch_unchecked(
                    &self.client,
                    Self::grid_1d(src_count as u64),
                    CubeDim::new_1d(BLOCK_SIZE as u32),
                    addr,
                    self.unary_leaf_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&s_dims),
                    Self::buf::<u32>(&s_meta),
                    Self::buf::<u64>(&s_vc),
                    src_lvl_or_len as u32,
                    s_base,
                    s_stride,
                    src_count,
                    s_gbase,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
            return Ok(());
        }

        self.emit_frontier_unary_or_parens_batched(
            true,
            is_root,
            src_lvl_or_len,
            src_count,
            target_len,
            s_dims,
            s_meta,
            s_vc,
            s_base,
            s_stride,
            s_gbase,
        )
    }

    fn emit_frontier_unary_or_parens_batched(
        &mut self,
        is_parens: bool,
        is_root: bool,
        src_lvl_or_len: usize,
        src_count: usize,
        target_len: usize,
        s_dims: Handle,
        s_meta: Handle,
        s_vc: Handle,
        s_base: usize,
        s_stride: usize,
        s_gbase: u32,
    ) -> Result<(), String> {
        let fanout = if is_parens {
            1u64
        } else {
            self.unary_all_mask.count_ones() as u64
        };
        if fanout == 0 {
            return Ok(());
        }
        let prune_by_hash = target_len + 3 <= MAX_LENGTH;
        let flags = pack_kernel_flags(is_root, false, false, prune_by_hash, false);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);

        let mut pos = 0usize;
        while pos < src_count {
            self.ensure_frontier_space(target_len, fanout)?;
            let free_slots = {
                let dst = self.frontiers[target_len].as_ref().unwrap();
                dst.cap as u64 - dst.h_upper
            };
            let batch = (src_count - pos).min((free_slots / fanout).max(1) as usize);
            let dst = self.frontiers[target_len].as_ref().unwrap();
            let addr = self.addr_type_for(&[
                &self.all_cache_out_dims,
                &s_dims,
                &dst.out_dims,
                &self.d_frontier_traces,
                &self.d_global_hash,
            ]);

            unsafe {
                if is_parens {
                    k_parens_emit::launch_unchecked(
                        &self.client,
                        Self::grid_1d(batch as u64),
                        dim,
                        addr,
                        flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<u64>(&self.d_cache_lvl_info),
                        Self::buf::<u32>(&self.d_hash_bloom),
                        self.bloom_word_mask,
                        Self::buf::<u64>(&self.d_global_hash),
                        self.global_hash_mask,
                        Self::buf::<Num>(&s_dims),
                        Self::buf::<u32>(&s_meta),
                        Self::buf::<u64>(&s_vc),
                        src_lvl_or_len as u32,
                        s_base,
                        s_stride,
                        pos,
                        batch,
                        s_gbase,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<Num>(&dst.out_dims),
                        Self::buf::<u32>(&dst.meta),
                        Self::buf::<u64>(&dst.var_counts),
                        dst.cap,
                        Self::buf::<u32>(&dst.d_count),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        dst.trace_base,
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                } else {
                    k_unary_emit::launch_unchecked(
                        &self.client,
                        Self::grid_1d(batch as u64),
                        dim,
                        addr,
                        self.unary_all_mask,
                        flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<u64>(&self.d_cache_lvl_info),
                        Self::buf::<u32>(&self.d_hash_bloom),
                        self.bloom_word_mask,
                        Self::buf::<u64>(&self.d_global_hash),
                        self.global_hash_mask,
                        Self::buf::<Num>(&s_dims),
                        Self::buf::<u32>(&s_meta),
                        Self::buf::<u64>(&s_vc),
                        src_lvl_or_len as u32,
                        s_base,
                        s_stride,
                        pos,
                        batch,
                        s_gbase,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<Num>(&dst.out_dims),
                        Self::buf::<u32>(&dst.meta),
                        Self::buf::<u64>(&dst.var_counts),
                        dst.cap,
                        Self::buf::<u32>(&dst.d_count),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        dst.trace_base,
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                }
            }
            self.frontiers[target_len].as_mut().unwrap().h_upper += batch as u64 * fanout;
            pos += batch;
        }
        Ok(())
    }
}
