#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::super::matcher::*;
use super::super::ops::*;
use super::bin_ops::*;
use super::dispatch::*;
use super::helpers::*;
use super::unary::dispatch_unary_leaf_item;
use crate::params::{MatcherConfig, Num};

macro_rules! gen_gpu_bin_kernel_dispatchers {
    ($([$idx:expr => $_Op:ty]),* $(,)?) => {
        #[cube]
        pub(super) fn dispatch_leaf_fast(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            goal0: Num,
            outer_out0: Num,
            outer_meta: u32,
            outer_vc: u64,
            outer_id: u32,
            outer_prec: u8,
            outer_level_or_len: u32,
            outer_base: usize,
            outer_stride: usize,
            outer_idx: usize,
            inner_level: u32,
            target_len: u32,
            cache_out_dims: &[Num],
            outer_dims: &[Num],
            inner_base: usize,
            inner_count: usize,
            inner_meta_buf: &[u32],
            inner_vc_buf: &[u64],
            inner_global_id_base: u32,
            inner_bkt_out0: &[Num],
            inner_bkt_ranges: &[u64],
            inner_out0_hash: &[u64],
            inner_num_buckets: usize,
            inner_out0_hash_mask: u32,
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    leaf_fast_dir(
                        comptime!($idx),
                        is_root,
                        is_bwd,
                        goal0,
                        outer_out0,
                        outer_meta,
                        outer_vc,
                        outer_id,
                        outer_prec,
                        outer_level_or_len,
                        outer_base,
                        outer_stride,
                        outer_idx,
                        inner_level,
                        target_len,
                        cache_out_dims,
                        outer_dims,
                        inner_base,
                        inner_count,
                        inner_meta_buf,
                        inner_vc_buf,
                        inner_global_id_base,
                        inner_bkt_out0,
                        inner_bkt_ranges,
                        inner_out0_hash,
                        inner_num_buckets,
                        inner_out0_hash_mask,
                        goal, inputs,
                        frontier_traces,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            )*
        }

        #[cube]
        fn dispatch_bucket_scan_active(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            goal0: Num,
            outer_out0: Num,
            outer_prec: u8,
            outer_level_or_len: u32,
            outer_base: usize,
            outer_stride: usize,
            outer_idx: usize,
            inner_level: u32,
            cache_out_dims: &[Num],
            outer_dims: &[Num],
            goal: &[Num], _inputs: &Tensor<Num>,
        ) -> u32 {
            let mut active = 0u32;
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    let bit = comptime!(1u32 << ((op_mask & ((1u64 << ($idx)) - 1u64)).count_ones()));
                    if outer_prec_can_pass_op(
                        comptime!($idx),
                        is_root,
                        is_bwd,
                        outer_prec,
                        outer_level_or_len,
                        inner_level,
                    ) {
                        if comptime!(MatcherConfig::EXACT_GOAL) {
                            let st = op_solve_out0(comptime!($idx), is_bwd, outer_out0, goal0);
                            if st.cls == comptime!(CLS_BUCKET_SCAN) {
                                let dim_ok = outer_can_match_all_dims(
                                    comptime!($idx),
                                    is_root,
                                    is_bwd,
                                    cache_out_dims,
                                    outer_dims,
                                    outer_base,
                                    outer_stride,
                                    outer_idx,
                                    goal,
                                );
                                if dim_ok {
                                    active |= bit;
                                }
                            }
                        } else {
                            active |= bit;
                        }
                    }
                }
            )*
            active
        }

        #[cube]
        fn dispatch_bucket_scan_eval(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            goal0: Num,
            active_mask: u32,
            block_mask: u32,
            outer_out0: Num,
            outer_meta: u32,
            outer_vc: u64,
            outer_id: u32,
            outer_level_or_len: u32,
            outer_base: usize,
            outer_stride: usize,
            outer_idx: usize,
            target_len: u32,
            b_min: Num,
            b_max: Num,
            tile_len: usize,
            s_bkt_out0: &Shared<[Num]>,
            s_bkt_start: &Shared<[u32]>,
            s_bkt_len: &Shared<[u32]>,
            cache_out_dims: &[Num],
            outer_dims: &[Num],
            inner_base: usize,
            inner_count: usize,
            inner_meta_buf: &[u32],
            inner_vc_buf: &[u64],
            inner_global_id_base: u32,
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    let bit = comptime!(1u32 << ((op_mask & ((1u64 << ($idx)) - 1u64)).count_ones()));
                    if (block_mask & bit) != 0u32 && (active_mask & bit) != 0u32 {
                        bucket_scan_eval_op(
                            comptime!($idx),
                            is_root,
                            is_bwd,
                            goal0,
                            outer_out0,
                            outer_meta,
                            outer_vc,
                            outer_id,
                            outer_level_or_len,
                            outer_base,
                            outer_stride,
                            outer_idx,
                            target_len,
                            b_min,
                            b_max,
                            tile_len,
                            s_bkt_out0,
                            s_bkt_start,
                            s_bkt_len,
                            cache_out_dims,
                            outer_dims,
                            inner_base,
                            inner_count,
                            inner_meta_buf,
                            inner_vc_buf,
                            inner_global_id_base,
                            goal, inputs,
                            frontier_traces,
                            trace_bases,
                            matches,
                            match_count,
                        );
                    }
                }
            )*
        }

        #[cube]
        pub(super) fn dispatch_flat_leaf_active(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            goal0: Num,
            outer_out0: Num,
            outer_prec: u8,
            outer_level_or_len: u32,
            outer_base: usize,
            outer_stride: usize,
            outer_idx: usize,
            inner_level: u32,
            cache_out_dims: &[Num],
            outer_dims: &[Num],
            goal: &[Num], _inputs: &Tensor<Num>,
        ) -> u32 {
            let mut active = 0u32;
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    let bit = comptime!(1u32 << ((op_mask & ((1u64 << ($idx)) - 1u64)).count_ones()));
                    if outer_prec_can_pass_op(
                        comptime!($idx),
                        is_root,
                        is_bwd,
                        outer_prec,
                        outer_level_or_len,
                        inner_level,
                    ) {
                        if comptime!(MatcherConfig::EXACT_GOAL) {
                            let st = op_solve_out0(comptime!($idx), is_bwd, outer_out0, goal0);
                            let not_none = st.cls != comptime!(CLS_TARGETS)
                                || st.n_targets > 0u32
                                || st.is_shift_inline;
                            if not_none {
                                let dim_ok = outer_can_match_all_dims(
                                    comptime!($idx),
                                    is_root,
                                    is_bwd,
                                    cache_out_dims,
                                    outer_dims,
                                    outer_base,
                                    outer_stride,
                                    outer_idx,
                                    goal,
                                );
                                if dim_ok {
                                    active |= bit;
                                }
                            }
                        } else {
                            active |= bit;
                        }
                    }
                }
            )*
            active
        }

        #[cube]
        pub(super) fn dispatch_flat_leaf_eval(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            goal0: Num,
            active_mask: u32,
            outer_out0: Num,
            outer_meta: u32,
            outer_vc: u64,
            outer_id: u32,
            outer_level_or_len: u32,
            outer_base: usize,
            outer_stride: usize,
            outer_idx: usize,
            inner_out0: Num,
            inner_meta: u32,
            inner_vc: u64,
            inner_id: u32,
            inner_base: usize,
            inner_count: usize,
            j: usize,
            cache_out_dims: &[Num],
            outer_dims: &[Num],
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    let bit = comptime!(1u32 << ((op_mask & ((1u64 << ($idx)) - 1u64)).count_ones()));
                    if (active_mask & bit) != 0u32 {
                        flat_leaf_eval_op(
                            comptime!($idx),
                            is_root,
                            is_bwd,
                            goal0,
                            outer_out0,
                            outer_meta,
                            outer_vc,
                            outer_id,
                            outer_level_or_len,
                            outer_base,
                            outer_stride,
                            outer_idx,
                            inner_out0,
                            inner_meta,
                            inner_vc,
                            inner_id,
                            inner_base,
                            inner_count,
                            j,
                            cache_out_dims,
                            outer_dims,
                            goal, inputs,
                            frontier_traces,
                            trace_bases,
                            matches,
                            match_count,
                        );
                    }
                }
            )*
        }

        #[cube]
        pub(super) fn dispatch_preleaf_unary_bin(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            goal_is_binary: bool,
            #[comptime] unary_leaf_mask: u64,
            goal0: Num,
            l_meta: u32,
            l_vc: u64,
            l_id: u32,
            l_out0: Num,
            r_meta: u32,
            r_vc: u64,
            r_id: u32,
            r0: Num,
            left_level_or_len: u32,
            l_base: usize,
            l_stride: usize,
            i: usize,
            r_base: usize,
            r_count: usize,
            j: usize,
            target_len: u32,
            cache_out_dims: &[Num],
            l_dims: &[Num],
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    preleaf_unary_op_dir(
                        comptime!($idx),
                        is_root,
                        is_bwd,
                        goal_is_binary,
                        unary_leaf_mask,
                        goal0,
                        l_meta,
                        l_vc,
                        l_id,
                        l_out0,
                        r_meta,
                        r_vc,
                        r_id,
                        r0,
                        left_level_or_len,
                        l_base,
                        l_stride,
                        i,
                        r_base,
                        r_count,
                        j,
                        target_len,
                        cache_out_dims,
                        l_dims,
                        goal, inputs,
                        frontier_traces,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            )*
        }

        #[cube]
        fn dispatch_nonleaf_count(
            #[comptime] op_mask: u64,
            is_root: bool,
            l_meta: u32,
            l_id: u32,
            r_meta: u32,
            r_id: u32,
        ) -> u32 {
            let mut cnt = 0u32;
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    if gpu_bin_can_apply(comptime!($idx), l_meta, l_id, r_meta, r_id) {
                        cnt += 1u32;
                    }
                    if !is_root {
                        if gpu_bin_can_apply(comptime!($idx), r_meta, r_id, l_meta, l_id) {
                            cnt += 1u32;
                        }
                    }
                }
            )*
            cnt
        }

        #[cube]
        pub(super) fn dispatch_nonleaf_mask(
            #[comptime] op_mask: u64,
            is_bwd: bool,
            l_meta: u32,
            l_id: u32,
            r_meta: u32,
            r_id: u32,
        ) -> u32 {
            let mut mask = 0u32;
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    let bit = comptime!(1u32 << ((op_mask & ((1u64 << ($idx)) - 1u64)).count_ones()));
                    let ok = if is_bwd {
                        gpu_bin_can_apply(comptime!($idx), r_meta, r_id, l_meta, l_id)
                    } else {
                        gpu_bin_can_apply(comptime!($idx), l_meta, l_id, r_meta, r_id)
                    };
                    if ok {
                        mask |= bit;
                    }
                }
            )*
            mask
        }

        #[cube]
        pub(super) fn dispatch_nonleaf_eval_one(
            #[comptime] op_mask: u64,
            is_root: bool,
            is_bwd: bool,
            bit: u32,
            cache_out_dims: &[Num],
            l_dims: &[Num],
            l_base: usize,
            l_stride: usize,
            l_idx: usize,
            r_base: usize,
            r_stride: usize,
            r_idx: usize,
            out_buf: &mut Array<Num>,
        ) -> NonleafEvalInfo {
            let mut ok = false;
            let mut prec = 0u8;
            let mut op_idx = 0u8;
            $(
                if comptime!((op_mask & (1u64 << ($idx))) != 0u64) {
                    let op_bit = comptime!(1u32 << ((op_mask & ((1u64 << ($idx)) - 1u64)).count_ones()));
                    if bit == op_bit {
                        let info = eval_nonleaf_op_vec(
                            comptime!($idx),
                            is_root,
                            is_bwd,
                            cache_out_dims,
                            l_dims,
                            l_base,
                            l_stride,
                            l_idx,
                            r_base,
                            r_stride,
                            r_idx,
                            out_buf,
                        );
                        ok = info.ok;
                        prec = info.prec;
                        op_idx = info.op_idx;
                    }
                }
            )*
            NonleafEvalInfo { ok, prec, op_idx }
        }
    };
}

crate::params::for_each_binary_op!(gen_gpu_bin_kernel_dispatchers);

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_bin_leaf_fast(
    #[comptime] op_mask: u64,
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    unary_target_len: u32,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    outer_meta_buf: &[u32],
    outer_vc_buf: &[u64],
    outer_level_or_len: u32,
    outer_base: usize,
    outer_stride: usize,
    outer_count: usize,
    outer_start: usize,
    outer_global_id_base: u32,
    inner_level: u32,
    inner_base: usize,
    inner_count: usize,
    inner_meta_buf: &[u32],
    inner_vc_buf: &[u64],
    inner_global_id_base: u32,
    inner_bkt_out0: &[Num],
    inner_bkt_ranges: &[u64],
    inner_out0_hash: &[u64],
    inner_num_buckets: usize,
    inner_out0_hash_mask: u32,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;
    let swap_oi = (flags & comptime!(FLAG_SWAP_OI)) != 0u32;
    let do_unary_leaf2 = (flags & comptime!(FLAG_DO_UNARY_LEAF2)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;
    let both_dirs = (flags & comptime!(FLAG_BOTH_DIRS)) != 0u32;
    let goal0 = goal[0usize];
    let n_dirs = if is_root && !both_dirs { 1u32 } else { 2u32 };

    let outer_end = outer_start + outer_count;
    let mut outer_idx = outer_start + (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while outer_idx < outer_end {
        let outer_out0 = load_src_out0(is_root, cache_out_dims, outer_dims, outer_base, outer_idx);
        let outer_meta = outer_meta_buf[outer_idx];
        let outer_vc = gpu_load_vc(outer_meta, outer_vc_buf, outer_idx);
        let outer_id = load_src_id(is_root, outer_global_id_base, outer_idx);
        let outer_prec = meta_prec(outer_meta);

        for dir in 0u32..n_dirs {
            let is_bwd = if both_dirs || !is_root {
                dir == 1u32
            } else {
                swap_oi
            };
            dispatch_leaf_fast(
                op_mask,
                is_root,
                is_bwd,
                goal0,
                outer_out0,
                outer_meta,
                outer_vc,
                outer_id,
                outer_prec,
                outer_level_or_len,
                outer_base,
                outer_stride,
                outer_idx,
                inner_level,
                target_len,
                cache_out_dims,
                outer_dims,
                inner_base,
                inner_count,
                inner_meta_buf,
                inner_vc_buf,
                inner_global_id_base,
                inner_bkt_out0,
                inner_bkt_ranges,
                inner_out0_hash,
                inner_num_buckets,
                inner_out0_hash_mask,
                goal,
                inputs,
                frontier_traces,
                trace_bases,
                matches,
                match_count,
            );
        }

        if do_unary_leaf2 {
            if gpu_can_use_required_vars(outer_vc, unary_target_len)
                && gpu_uses_required_vars(outer_vc)
            {
                dispatch_unary_leaf_item(
                    is_root,
                    true,
                    goal_is_binary,
                    unary_all_mask,
                    unary_leaf_mask,
                    goal0,
                    outer_out0,
                    outer_meta,
                    outer_vc,
                    outer_id,
                    outer_prec,
                    outer_level_or_len,
                    outer_idx,
                    cache_out_dims,
                    outer_dims,
                    outer_base,
                    outer_stride,
                    goal,
                    inputs,
                    frontier_traces,
                    trace_bases,
                    matches,
                    match_count,
                );
            }
        }

        outer_idx += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_bin_leaf_bucket_scan(
    #[comptime] op_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    outer_meta_buf: &[u32],
    outer_vc_buf: &[u64],
    outer_level_or_len: u32,
    outer_base: usize,
    outer_stride: usize,
    outer_count: usize,
    outer_start: usize,
    outer_global_id_base: u32,
    inner_level: u32,
    inner_base: usize,
    inner_count: usize,
    inner_meta_buf: &[u32],
    inner_vc_buf: &[u64],
    inner_global_id_base: u32,
    inner_bkt_out0: &[Num],
    inner_bkt_ranges: &[u64],
    inner_num_buckets: usize,
    buckets_per_block_y: usize,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;
    let swap_oi = (flags & comptime!(FLAG_SWAP_OI)) != 0u32;
    let both_dirs = (flags & comptime!(FLAG_BOTH_DIRS)) != 0u32;
    let goal0 = goal[0usize];

    let tid = UNIT_POS_X as usize;
    let mut s_bkt_out0 = Shared::<[Num]>::new_slice(comptime!(BLOCK_SIZE));
    let mut s_bkt_start = Shared::<[u32]>::new_slice(comptime!(BLOCK_SIZE));
    let mut s_bkt_len = Shared::<[u32]>::new_slice(comptime!(BLOCK_SIZE));
    let mut s_or = Shared::<[u32]>::new_slice(comptime!(BLOCK_SIZE * 2));

    let b_global_start = (CUBE_POS_Y as usize) * buckets_per_block_y;
    let b_global_end = if b_global_start + buckets_per_block_y < inner_num_buckets {
        b_global_start + buckets_per_block_y
    } else {
        inner_num_buckets
    };

    let outer_end = outer_start + outer_count;
    let mut block_outer_base = outer_start + (CUBE_POS_X * CUBE_DIM_X) as usize;
    let grid_stride_x = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while block_outer_base < outer_end {
        let outer_idx = block_outer_base + tid;
        let mut outer_out0 = Num::from_int(0);
        let mut outer_meta = 0u32;
        let mut outer_vc = 0u64;
        let mut outer_id = 0u32;
        let mut active_fwd = 0u32;
        let mut active_bwd = 0u32;

        if outer_idx < outer_end {
            outer_out0 = load_src_out0(is_root, cache_out_dims, outer_dims, outer_base, outer_idx);
            outer_meta = outer_meta_buf[outer_idx];
            outer_vc = gpu_load_vc(outer_meta, outer_vc_buf, outer_idx);
            outer_id = load_src_id(is_root, outer_global_id_base, outer_idx);
            let outer_prec = meta_prec(outer_meta);

            for dir in 0u32..2u32 {
                let is_bwd = dir == 1u32;
                let need_dir = if is_bwd {
                    both_dirs || !is_root || swap_oi
                } else {
                    both_dirs || !is_root || !swap_oi
                };
                if need_dir {
                    let act = dispatch_bucket_scan_active(
                        op_mask,
                        is_root,
                        is_bwd,
                        goal0,
                        outer_out0,
                        outer_prec,
                        outer_level_or_len,
                        outer_base,
                        outer_stride,
                        outer_idx,
                        inner_level,
                        cache_out_dims,
                        outer_dims,
                        goal,
                        inputs,
                    );
                    if is_bwd {
                        active_bwd = act;
                    } else {
                        active_fwd = act;
                    }
                }
            }
        }

        s_or[tid] = active_fwd;
        s_or[comptime!(BLOCK_SIZE) + tid] = active_bwd;
        sync_cube();
        let s1 = comptime!(BLOCK_SIZE / 8);
        if tid < s1 {
            let mut v0 = s_or[tid];
            let mut v1 = s_or[comptime!(BLOCK_SIZE) + tid];
            #[unroll]
            for k in 1usize..8usize {
                v0 |= s_or[tid + k * s1];
                v1 |= s_or[comptime!(BLOCK_SIZE) + tid + k * s1];
            }
            s_or[tid] = v0;
            s_or[comptime!(BLOCK_SIZE) + tid] = v1;
        }
        sync_cube();
        let final_cnt = comptime!(if BLOCK_SIZE >= 64 {
            BLOCK_SIZE / 64
        } else {
            BLOCK_SIZE / 8
        });
        if comptime!(BLOCK_SIZE >= 64) {
            if tid < final_cnt {
                let off = tid * 8usize;
                let mut v0 = s_or[off];
                let mut v1 = s_or[comptime!(BLOCK_SIZE) + off];
                #[unroll]
                for k in 1usize..8usize {
                    v0 |= s_or[off + k];
                    v1 |= s_or[comptime!(BLOCK_SIZE) + off + k];
                }
                s_or[tid] = v0;
                s_or[comptime!(BLOCK_SIZE) + tid] = v1;
            }
            sync_cube();
        }

        let mut block_fwd = 0u32;
        let mut block_bwd = 0u32;
        #[unroll]
        for k in 0usize..final_cnt {
            block_fwd |= s_or[k];
            block_bwd |= s_or[comptime!(BLOCK_SIZE) + k];
        }

        if (block_fwd | block_bwd) != 0u32 {
            let mut b_base = b_global_start;
            while b_base < b_global_end {
                let rem = b_global_end - b_base;
                let tile_len = if rem < comptime!(BLOCK_SIZE) {
                    rem
                } else {
                    comptime!(BLOCK_SIZE)
                };
                if tid < tile_len {
                    s_bkt_out0[tid] = inner_bkt_out0[b_base + tid];
                    let r64 = inner_bkt_ranges[b_base + tid];
                    s_bkt_start[tid] = bkt_range_start(r64);
                    s_bkt_len[tid] = bkt_range_len(r64);
                }
                sync_cube();

                let b_min = s_bkt_out0[0usize];
                let b_max = s_bkt_out0[tile_len - 1usize];

                for dir in 0u32..2u32 {
                    let is_bwd = dir == 1u32;
                    let run_dir = if is_bwd {
                        (both_dirs || !is_root || swap_oi) && block_bwd != 0u32
                    } else {
                        (both_dirs || !is_root || !swap_oi) && block_fwd != 0u32
                    };
                    if run_dir {
                        let act = if is_bwd { active_bwd } else { active_fwd };
                        let blk = if is_bwd { block_bwd } else { block_fwd };
                        dispatch_bucket_scan_eval(
                            op_mask,
                            is_root,
                            is_bwd,
                            goal0,
                            act,
                            blk,
                            outer_out0,
                            outer_meta,
                            outer_vc,
                            outer_id,
                            outer_level_or_len,
                            outer_base,
                            outer_stride,
                            outer_idx,
                            target_len,
                            b_min,
                            b_max,
                            tile_len,
                            &s_bkt_out0,
                            &s_bkt_start,
                            &s_bkt_len,
                            cache_out_dims,
                            outer_dims,
                            inner_base,
                            inner_count,
                            inner_meta_buf,
                            inner_vc_buf,
                            inner_global_id_base,
                            goal,
                            inputs,
                            frontier_traces,
                            trace_bases,
                            matches,
                            match_count,
                        );
                    }
                }
                sync_cube();
                b_base += comptime!(BLOCK_SIZE);
            }
        }
        block_outer_base += grid_stride_x;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_bin_leaf_flat(
    #[comptime] op_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    outer_meta_buf: &[u32],
    outer_vc_buf: &[u64],
    outer_level_or_len: u32,
    outer_base: usize,
    outer_stride: usize,
    outer_count: usize,
    outer_start: usize,
    outer_global_id_base: u32,
    inner_level: u32,
    inner_base: usize,
    inner_count: usize,
    inner_meta_buf: &[u32],
    inner_vc_buf: &[u64],
    inner_global_id_base: u32,
    items_per_block_y: usize,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;
    let swap_oi = (flags & comptime!(FLAG_SWAP_OI)) != 0u32;
    let both_dirs = (flags & comptime!(FLAG_BOTH_DIRS)) != 0u32;
    let goal0 = goal[0usize];

    let j_start = (CUBE_POS_Y as usize) * items_per_block_y;
    let j_end = if j_start + items_per_block_y < inner_count {
        j_start + items_per_block_y
    } else {
        inner_count
    };

    let outer_end = outer_start + outer_count;
    let mut outer_idx = outer_start + (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride_x = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while outer_idx < outer_end {
        let outer_out0 = load_src_out0(is_root, cache_out_dims, outer_dims, outer_base, outer_idx);
        let outer_meta = outer_meta_buf[outer_idx];
        let outer_vc = gpu_load_vc(outer_meta, outer_vc_buf, outer_idx);
        let outer_id = load_src_id(is_root, outer_global_id_base, outer_idx);
        let outer_prec = meta_prec(outer_meta);
        let outer_lit = meta_is_literal(outer_meta);

        let mut active_fwd = 0u32;
        let mut active_bwd = 0u32;
        for dir in 0u32..2u32 {
            let is_bwd = dir == 1u32;
            let need_dir = if is_bwd {
                both_dirs || !is_root || swap_oi
            } else {
                both_dirs || !is_root || !swap_oi
            };
            if need_dir {
                let act = dispatch_flat_leaf_active(
                    op_mask,
                    is_root,
                    is_bwd,
                    goal0,
                    outer_out0,
                    outer_prec,
                    outer_level_or_len,
                    outer_base,
                    outer_stride,
                    outer_idx,
                    inner_level,
                    cache_out_dims,
                    outer_dims,
                    goal,
                    inputs,
                );
                if is_bwd {
                    active_bwd = act;
                } else {
                    active_fwd = act;
                }
            }
        }

        if (active_fwd | active_bwd) != 0u32 {
            for j in j_start..j_end {
                let inner_meta = inner_meta_buf[j];
                if !(outer_lit && meta_is_literal(inner_meta)) {
                    let inner_vc = gpu_load_vc(inner_meta, inner_vc_buf, j);
                    let vc_res = gpu_add_var_counts(outer_vc, inner_vc, target_len);
                    if vc_res.ok && gpu_uses_required_vars(vc_res.vc) {
                        let inner_out0 = cache_out_dims[inner_base + j];
                        let inner_id = inner_global_id_base + u32::cast_from(j);
                        if active_fwd != 0u32 {
                            dispatch_flat_leaf_eval(
                                op_mask,
                                is_root,
                                false,
                                goal0,
                                active_fwd,
                                outer_out0,
                                outer_meta,
                                outer_vc,
                                outer_id,
                                outer_level_or_len,
                                outer_base,
                                outer_stride,
                                outer_idx,
                                inner_out0,
                                inner_meta,
                                inner_vc,
                                inner_id,
                                inner_base,
                                inner_count,
                                j,
                                cache_out_dims,
                                outer_dims,
                                goal,
                                inputs,
                                frontier_traces,
                                trace_bases,
                                matches,
                                match_count,
                            );
                        }
                        if active_bwd != 0u32 {
                            dispatch_flat_leaf_eval(
                                op_mask,
                                is_root,
                                true,
                                goal0,
                                active_bwd,
                                outer_out0,
                                outer_meta,
                                outer_vc,
                                outer_id,
                                outer_level_or_len,
                                outer_base,
                                outer_stride,
                                outer_idx,
                                inner_out0,
                                inner_meta,
                                inner_vc,
                                inner_id,
                                inner_base,
                                inner_count,
                                j,
                                cache_out_dims,
                                outer_dims,
                                goal,
                                inputs,
                                frontier_traces,
                                trace_bases,
                                matches,
                                match_count,
                            );
                        }
                    }
                }
            }
        }

        outer_idx += grid_stride_x;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_bin_preleaf_unary(
    #[comptime] op_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    l_dims: &[Num],
    l_meta_buf: &[u32],
    l_vc_buf: &[u64],
    left_level_or_len: u32,
    l_base: usize,
    l_stride: usize,
    l_start: usize,
    l_count: usize,
    l_global_id_base: u32,
    r_base: usize,
    r_count: usize,
    r_meta_buf: &[u32],
    r_vc_buf: &[u64],
    r_start: usize,
    r_batch: usize,
    r_global_id_base: u32,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;
    let goal0 = goal[0usize];
    let n_dirs = if is_root { 1u32 } else { 2u32 };

    let mut tid = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    let total = l_count * r_batch;

    while tid < total {
        let i = l_start + tid / r_batch;
        let j = r_start + tid % r_batch;
        let l_meta = l_meta_buf[i];
        let r_meta = r_meta_buf[j];

        if !(meta_is_literal(l_meta) && meta_is_literal(r_meta)) {
            let l_vc = gpu_load_vc(l_meta, l_vc_buf, i);
            let r_vc = gpu_load_vc(r_meta, r_vc_buf, j);
            let vc_res = gpu_add_var_counts(l_vc, r_vc, target_len);
            if vc_res.ok && gpu_uses_required_vars(vc_res.vc) {
                let l_out0 = load_src_out0(is_root, cache_out_dims, l_dims, l_base, i);
                let l_id = load_src_id(is_root, l_global_id_base, i);
                let r_id = r_global_id_base + u32::cast_from(j);
                let r0 = cache_out_dims[r_base + j];

                for dir in 0u32..n_dirs {
                    let is_bwd = dir == 1u32;
                    dispatch_preleaf_unary_bin(
                        op_mask,
                        is_root,
                        is_bwd,
                        goal_is_binary,
                        unary_leaf_mask,
                        goal0,
                        l_meta,
                        l_vc,
                        l_id,
                        l_out0,
                        r_meta,
                        r_vc,
                        r_id,
                        r0,
                        left_level_or_len,
                        l_base,
                        l_stride,
                        i,
                        r_base,
                        r_count,
                        j,
                        target_len,
                        cache_out_dims,
                        l_dims,
                        goal,
                        inputs,
                        frontier_traces,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            }
        }
        tid += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_bin_nonleaf_count(
    #[comptime] op_mask: u64,
    flags: u32,
    l_meta_buf: &[u32],
    l_vc_buf: &[u64],
    l_start: usize,
    l_count: usize,
    l_global_id_base: u32,
    r_meta_buf: &[u32],
    r_vc_buf: &[u64],
    r_start: usize,
    r_batch: usize,
    r_global_id_base: u32,
    target_len: u32,
    cand_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;

    let unit = UNIT_POS_X as usize;
    let mut s_sum = Shared::<[u32]>::new_slice(comptime!(BLOCK_SIZE));
    let mut tid = (CUBE_POS_X * CUBE_DIM_X) as usize + unit;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    let total = l_count * r_batch;
    let mut local_cnt = 0u32;

    while tid < total {
        let i = l_start + tid / r_batch;
        let j = r_start + tid % r_batch;
        let l_meta = l_meta_buf[i];
        let r_meta = r_meta_buf[j];

        if !(meta_is_literal(l_meta) && meta_is_literal(r_meta)) {
            let vc_res = gpu_add_var_counts(
                gpu_load_vc(l_meta, l_vc_buf, i),
                gpu_load_vc(r_meta, r_vc_buf, j),
                target_len,
            );
            if vc_res.ok {
                let l_id = load_src_id(is_root, l_global_id_base, i);
                let r_id = r_global_id_base + u32::cast_from(j);
                local_cnt += dispatch_nonleaf_count(op_mask, is_root, l_meta, l_id, r_meta, r_id);
            }
        }
        tid += grid_stride;
    }

    s_sum[unit] = local_cnt;
    sync_cube();
    let s1 = comptime!(BLOCK_SIZE / 8);
    if unit < s1 {
        let mut v = s_sum[unit];
        #[unroll]
        for k in 1usize..8usize {
            v += s_sum[unit + k * s1];
        }
        s_sum[unit] = v;
    }
    sync_cube();
    let final_cnt = comptime!(if BLOCK_SIZE >= 64 {
        BLOCK_SIZE / 64
    } else {
        BLOCK_SIZE / 8
    });
    if comptime!(BLOCK_SIZE >= 64) {
        if unit < final_cnt {
            let off = unit * 8usize;
            let mut v = s_sum[off];
            #[unroll]
            for k in 1usize..8usize {
                v += s_sum[off + k];
            }
            s_sum[unit] = v;
        }
        sync_cube();
    }
    if unit == 0usize {
        let mut total_block = 0u32;
        #[unroll]
        for k in 0usize..final_cnt {
            total_block += s_sum[k];
        }
        if total_block > 0u32 {
            Atomic::fetch_add(&cand_count[0usize], total_block);
        }
    }
}

#[cube]
fn nonleaf_emit_passes(
    #[comptime] op_mask: u64,
    is_root: bool,
    prune_by_hash: bool,
    fwd_mask: u32,
    bwd_mask: u32,
    req_vars: bool,
    l_vc: u64,
    r_vc: u64,
    vc_val: u64,
    l_meta: u32,
    r_meta: u32,
    l_id: u32,
    r_id: u32,
    left_level_or_len: u32,
    l_dims: &[Num],
    l_base: usize,
    l_stride: usize,
    i: usize,
    r_base: usize,
    r_count: usize,
    j: usize,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    dst_dims: &mut [Num],
    dst_meta: &mut [u32],
    dst_vc: &mut [u64],
    dst_cap: usize,
    dst_count: &[Atomic<u32>],
    frontier_traces: &mut [u32],
    dst_trace_base: usize,
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
    let max_pass = if is_root { 1u32 } else { 2u32 };
    let mut pass = 0u32;
    let mut rem = fwd_mask;
    let mut cur_bwd = false;

    while pass < max_pass {
        if rem == 0u32 {
            pass += 1u32;
            if pass < max_pass {
                rem = bwd_mask;
                cur_bwd = true;
            }
        } else {
            let bit = 1u32 << rem.trailing_zeros();
            rem ^= bit;

            let eval = dispatch_nonleaf_eval_one(
                op_mask,
                is_root,
                cur_bwd,
                bit,
                cache_out_dims,
                l_dims,
                l_base,
                l_stride,
                i,
                r_base,
                r_count,
                j,
                &mut out_buf,
            );
            if eval.ok {
                if req_vars {
                    let el_meta = if cur_bwd { r_meta } else { l_meta };
                    let er_meta = if cur_bwd { l_meta } else { r_meta };
                    let el_vc = if cur_bwd { r_vc } else { l_vc };
                    let er_vc = if cur_bwd { l_vc } else { r_vc };
                    if gpu_match_vec(
                        &mut out_buf,
                        goal,
                        inputs,
                        true,
                        eval.op_idx,
                        el_meta,
                        er_meta,
                        el_vc,
                        er_vc,
                    ) {
                        if is_root {
                            record_root_match(
                                comptime!(KIND_ROOT_BIN),
                                eval.op_idx,
                                l_id,
                                r_id,
                                false,
                                0u8,
                                matches,
                                match_count,
                            );
                        } else {
                            let sk = if cur_bwd {
                                comptime!(KIND_STEP_BIN_L)
                            } else {
                                comptime!(KIND_STEP_BIN_R)
                            };
                            record_frontier_match_rw(
                                left_level_or_len,
                                u32::cast_from(i),
                                sk,
                                eval.op_idx,
                                r_id,
                                frontier_traces,
                                trace_bases,
                                matches,
                                match_count,
                            );
                        }
                    }
                }

                let mut ok_bef = meta_ok_before_kw(r_meta);
                let mut ok_aft = meta_ok_after_kw(l_meta);
                let mut tr_l = l_id;
                let mut tr_r = r_id;
                let mut tr_k = u8::cast_from(comptime!(KIND_ROOT_BIN));
                let mut tr_pl = 0u8;
                if !is_root {
                    tr_pl = u8::cast_from(left_level_or_len);
                    if cur_bwd {
                        ok_bef = meta_ok_before_kw(l_meta);
                        ok_aft = meta_ok_after_kw(r_meta);
                        tr_l = r_id;
                        tr_r = u32::cast_from(i);
                        tr_k = comptime!(KIND_STEP_BIN_L);
                    } else {
                        tr_l = u32::cast_from(i);
                        tr_r = r_id;
                        tr_k = comptime!(KIND_STEP_BIN_R);
                    }
                }
                emit_to_frontier(
                    &mut out_buf,
                    eval.prec,
                    eval.op_idx,
                    ok_bef,
                    ok_aft,
                    target_len,
                    vc_val,
                    tr_l,
                    tr_r,
                    tr_k,
                    tr_pl,
                    prune_by_hash,
                    hash_bloom,
                    bloom_word_mask,
                    global_hash,
                    global_hash_mask,
                    cache_out_dims,
                    cache_lvl_info,
                    dst_dims,
                    dst_meta,
                    dst_vc,
                    dst_cap,
                    dst_count,
                    frontier_traces,
                    dst_trace_base,
                    goal,
                );
            }
        }
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_bin_nonleaf_emit(
    #[comptime] op_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    l_dims: &[Num],
    l_meta_buf: &[u32],
    l_vc_buf: &[u64],
    left_level_or_len: u32,
    l_base: usize,
    l_stride: usize,
    l_start: usize,
    l_count: usize,
    l_global_id_base: u32,
    r_base: usize,
    r_count: usize,
    r_meta_buf: &[u32],
    r_vc_buf: &[u64],
    r_start: usize,
    r_batch: usize,
    r_global_id_base: u32,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    dst_dims: &mut [Num],
    dst_meta: &mut [u32],
    dst_vc: &mut [u64],
    dst_cap: usize,
    dst_count: &[Atomic<u32>],
    frontier_traces: &mut [u32],
    dst_trace_base: usize,
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;
    let prune_by_hash = (flags & comptime!(FLAG_PRUNE_BY_HASH)) != 0u32;

    let mut tid = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    let total = l_count * r_batch;

    while tid < total {
        let i = l_start + tid / r_batch;
        let j = r_start + tid % r_batch;
        let l_meta = l_meta_buf[i];
        let r_meta = r_meta_buf[j];

        if !(meta_is_literal(l_meta) && meta_is_literal(r_meta)) {
            let l_vc = gpu_load_vc(l_meta, l_vc_buf, i);
            let r_vc = gpu_load_vc(r_meta, r_vc_buf, j);
            let vc_res = gpu_add_var_counts(l_vc, r_vc, target_len);
            if vc_res.ok {
                let req_vars = gpu_uses_required_vars(vc_res.vc);
                let l_id = load_src_id(is_root, l_global_id_base, i);
                let r_id = r_global_id_base + u32::cast_from(j);

                let fwd_mask = dispatch_nonleaf_mask(op_mask, false, l_meta, l_id, r_meta, r_id);
                let mut bwd_mask = 0u32;
                if !is_root {
                    bwd_mask = dispatch_nonleaf_mask(op_mask, true, l_meta, l_id, r_meta, r_id);
                }

                if (fwd_mask | bwd_mask) != 0u32 {
                    nonleaf_emit_passes(
                        op_mask,
                        is_root,
                        prune_by_hash,
                        fwd_mask,
                        bwd_mask,
                        req_vars,
                        l_vc,
                        r_vc,
                        vc_res.vc,
                        l_meta,
                        r_meta,
                        l_id,
                        r_id,
                        left_level_or_len,
                        l_dims,
                        l_base,
                        l_stride,
                        i,
                        r_base,
                        r_count,
                        j,
                        cache_out_dims,
                        cache_lvl_info,
                        hash_bloom,
                        bloom_word_mask,
                        global_hash,
                        global_hash_mask,
                        target_len,
                        goal,
                        inputs,
                        dst_dims,
                        dst_meta,
                        dst_vc,
                        dst_cap,
                        dst_count,
                        frontier_traces,
                        dst_trace_base,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            }
        }
        tid += grid_stride;
    }
}
