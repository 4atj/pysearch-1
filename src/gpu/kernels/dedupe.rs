#![allow(unused_assignments)]

//! Device-side within-frontier dedupe at flush entry. Duplicates share all output
//! dims, var_counts, and meta key bits (op_idx/prec masked out). Keep the highest
//! precedence (ties: meta then trace); mark records slots, chunked compaction keeps
//! winners. Tables reset per slice, so cross-slice duplicates are kept.

use cubecl::prelude::*;

use super::super::ops::*;
use crate::params::Num;

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_fill_u32(buf: &mut [u32], val: u32, count: usize) {
    let mut i = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    while i < count {
        buf[i] = val;
        i += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_dedupe_mark(
    base: usize,
    count: usize,
    cap: usize,
    table_mask: u32,
    table_len: usize,
    dims: &[Num],
    meta_buf: &[u32],
    vc_buf: &[u64],
    trace_base: usize,
    frontier_traces: &[u32],
    table: &[Atomic<u32>],
    slots: &mut [u32],
) {
    // `base` is the slice start; table/slots use global indices.
    // `slots[]` records the key slot or DEDUPE_NO_SLOT on probe exhaustion.
    let mut local = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    while local < count {
        let i = base + local;
        let meta = meta_buf[i];
        let key_meta = meta & comptime!(META_DEDUPE_KEY_MASK);
        let prec = meta_prec(meta);
        let vc = gpu_load_vc(meta, vc_buf, i);
        let mut arr = Array::<Num>::new(comptime!(GOAL_LEN));
        for d in 0usize..comptime!(GOAL_LEN) {
            arr[d] = dims[d * cap + i];
        }
        let mut h = gpu_hash_vec64(&mut arr);
        h = gpu_hash_finalize(
            h ^ (u64::cast_from(key_meta) * comptime!(DEDUPE_HASH_META_MIX))
                ^ (vc * comptime!(DEDUPE_HASH_VC_MIX)),
        );
        let mut pos = (u32::cast_from(h) & table_mask) as usize;
        let mut slot = u32::cast_from(comptime!(DEDUPE_NO_SLOT));
        let mut done = false;
        let mut steps = 0usize;
        while !done {
            if steps > table_len {
                // Probe exhaustion defaults to keep=1.
                done = true;
            } else {
                steps += 1usize;
                // Slots store owner_idx + 1 (0 = empty). On CUDA this is
                // atomicCAS, which returns the old value with no spurious
                // failures: old == 0 iff this thread claimed the slot.
                let old =
                    Atomic::compare_exchange_weak(&table[pos], 0u32, u32::cast_from(i) + 1u32);
                if old == 0u32 {
                    slot = u32::cast_from(pos);
                    done = true;
                } else {
                    let owner = (old - 1u32) as usize;
                    let ometa = meta_buf[owner];
                    let mut same = (ometa & comptime!(META_DEDUPE_KEY_MASK)) == key_meta;
                    if same {
                        let ovc = gpu_load_vc(ometa, vc_buf, owner);
                        same = ovc == vc;
                    }
                    if same {
                        for d in 0usize..comptime!(GOAL_LEN) {
                            if same && dims[d * cap + owner] != arr[d] {
                                same = false;
                            }
                        }
                    }
                    if same {
                        // Upgrade owner on higher precedence; ties keep lower index.
                        let mut cur = old;
                        let mut won = false;
                        let mut resolved = false;
                        while !resolved {
                            let co = (cur - 1u32) as usize;
                            let ometa = meta_buf[co];
                            let oprec = meta_prec(ometa);
                            let mut upgrade = prec > oprec;
                            // Equal-prec tie-break: full meta, then trace (deterministic).
                            if prec == oprec {
                                let mut cmp = 0i32;
                                if meta < ometa {
                                    cmp = -1i32;
                                } else if meta > ometa {
                                    cmp = 1i32;
                                } else {
                                    let ti = (trace_base + i) * comptime!(TRACE_WORDS);
                                    let to = (trace_base + co) * comptime!(TRACE_WORDS);
                                    for w in 0usize..comptime!(TRACE_WORDS) {
                                        if cmp == 0i32 {
                                            let vi = frontier_traces[ti + w];
                                            let vo = frontier_traces[to + w];
                                            if vi < vo {
                                                cmp = -1i32;
                                            } else if vi > vo {
                                                cmp = 1i32;
                                            }
                                        }
                                    }
                                }
                                if cmp < 0i32 {
                                    upgrade = true;
                                }
                            }
                            if !upgrade {
                                resolved = true;
                            } else {
                                let prev = Atomic::compare_exchange_weak(
                                    &table[pos],
                                    cur,
                                    u32::cast_from(i) + 1u32,
                                );
                                if prev == cur {
                                    won = true;
                                    resolved = true;
                                } else {
                                    // Slot replaced concurrently; retry against new owner.
                                    cur = prev;
                                }
                            }
                        }
                        // Losers skip the owner lookup during compaction.
                        slot = if won {
                            u32::cast_from(pos)
                        } else {
                            u32::cast_from(comptime!(DEDUPE_DROP))
                        };
                        done = true;
                    } else {
                        pos = (pos + 1usize) & (table_mask as usize);
                    }
                }
            }
        }
        slots[i] = slot;
        local += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_dedupe_chunk_copy(
    chunk_start: usize,
    chunk_len: usize,
    cap: usize,
    trace_base: usize,
    dims: &[Num],
    meta_buf: &[u32],
    vc_buf: &[u64],
    traces: &[u32],
    slots: &[u32],
    table: &[u32],
    chunk_dims: &mut [Num],
    chunk_meta: &mut [u32],
    chunk_vc: &mut [u64],
    chunk_traces: &mut [u32],
    counter: &[Atomic<u32>],
) {
    let mut local = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    while local < chunk_len {
        let idx = chunk_start + local;
        let slot = slots[idx];
        let keep = if slot == comptime!(DEDUPE_NO_SLOT) {
            true
        } else if slot == comptime!(DEDUPE_DROP) {
            false
        } else {
            table[slot as usize] == u32::cast_from(idx) + 1u32
        };
        if keep {
            let dest = Atomic::fetch_add(&counter[0], 1u32) as usize;
            for d in 0usize..comptime!(GOAL_LEN) {
                chunk_dims[d * comptime!(DEDUPE_CHUNK_ITEMS) + dest] = dims[d * cap + idx];
            }
            chunk_meta[dest] = meta_buf[idx];
            if comptime!(!SINGLE_VAR) {
                chunk_vc[dest] = vc_buf[idx];
            }
            let tp = (trace_base + idx) * comptime!(TRACE_WORDS);
            let cp = dest * comptime!(TRACE_WORDS);
            for w in 0usize..comptime!(TRACE_WORDS) {
                chunk_traces[cp + w] = traces[tp + w];
            }
        }
        local += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_dedupe_chunk_store(
    dest_start: usize,
    survivors: usize,
    cap: usize,
    trace_base: usize,
    chunk_dims: &[Num],
    chunk_meta: &[u32],
    chunk_vc: &[u64],
    chunk_traces: &[u32],
    dims: &mut [Num],
    meta_buf: &mut [u32],
    vc_buf: &mut [u64],
    traces: &mut [u32],
) {
    let mut local = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    while local < survivors {
        let dst = dest_start + local;
        for d in 0usize..comptime!(GOAL_LEN) {
            dims[d * cap + dst] = chunk_dims[d * comptime!(DEDUPE_CHUNK_ITEMS) + local];
        }
        meta_buf[dst] = chunk_meta[local];
        if comptime!(!SINGLE_VAR) {
            vc_buf[dst] = chunk_vc[local];
        }
        let tp = (trace_base + dst) * comptime!(TRACE_WORDS);
        let cp = local * comptime!(TRACE_WORDS);
        for w in 0usize..comptime!(TRACE_WORDS) {
            traces[tp + w] = chunk_traces[cp + w];
        }
        local += grid_stride;
    }
}
