#![allow(unused_assignments)]

//! Device-side within-frontier dedupe, run at flush entry before any
//! kernel in that flush reads the level.
//!
//! Two items are duplicates iff they agree on:
//! - all `GOAL_LEN` output dims,
//! - meta with the op_idx bits masked out. Every device consumer of
//!   op_idx is a parens gate (`op_idx < OP_INDEX_PARENS`); parens items
//!   are exactly the prec-15 items (binary prec <= 13, unary prec = 12),
//!   so the prec bits already in the key decide that gate,
//! - var_counts, via `gpu_load_vc` (under `SINGLE_VAR` this is the byte
//!   packed into meta).
//!
//! The first item to claim a key in the hash table is kept. Compaction
//! is chunked per slice: copy survivors to fixed scratch (atomic
//! counter), read the counter back on the host, store survivors over
//! the deduped prefix. The store range never overlaps a later chunk's
//! unread source (survivors so far <= items so far), and the cumulative
//! destination is carried across slices by the host. A fresh table per
//! slice means cross-slice duplicates are kept — the safe direction.
//! Only u32 counters ever return to the host.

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
    table: &[Atomic<u32>],
    keep: &mut [u32],
) {
    // `base` is the slice start (0 for a whole-batch dedupe); table
    // slots store global owner indices (base+local+1) so verify reads
    // hit the right frontier slot. keep[] is indexed globally too.
    let mut local = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    while local < count {
        let i = base + local;
        let meta = meta_buf[i];
        let key_meta = meta & !(comptime!(META_OP_MASK));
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
        // Default keep=1: only an exact-key owner found in the probe
        // chain can drop this item, so probe exhaustion (ruled out at
        // load <= 1/4) would degrade to baseline behaviour.
        let mut keep_i = 1u32;
        let mut done = false;
        let mut steps = 0usize;
        while !done {
            if steps > table_len {
                done = true;
            } else {
                steps += 1usize;
                // Slots store owner_idx + 1 (0 = empty). On CUDA this is
                // atomicCAS, which returns the old value with no spurious
                // failures: old == 0 iff this thread claimed the slot.
                let old =
                    Atomic::compare_exchange_weak(&table[pos], 0u32, u32::cast_from(i) + 1u32);
                if old == 0u32 {
                    keep_i = 1u32;
                    done = true;
                } else {
                    let owner = (old - 1u32) as usize;
                    let mut same = owner == i;
                    if !same {
                        let ometa = meta_buf[owner];
                        let okey = ometa & !(comptime!(META_OP_MASK));
                        if okey == key_meta {
                            let ovc = gpu_load_vc(ometa, vc_buf, owner);
                            if ovc == vc {
                                same = true;
                                for d in 0usize..comptime!(GOAL_LEN) {
                                    if same && dims[d * cap + owner] != arr[d] {
                                        same = false;
                                    }
                                }
                            }
                        }
                    }
                    if same {
                        keep_i = if owner == i { 1u32 } else { 0u32 };
                        done = true;
                    } else {
                        pos = (pos + 1usize) & (table_mask as usize);
                    }
                }
            }
        }
        keep[i] = keep_i;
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
    keep: &[u32],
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
        if keep[idx] != 0u32 {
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
