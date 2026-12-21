#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::super::matcher::*;
use super::super::ops::*;
use super::dispatch::*;
use super::helpers::*;
use crate::operator::{OP_BINARY_INDEX_TABLE, OP_INDEX_PARENS, OP_UNARY_INDEX_TABLE};
use crate::params::{
    GpuMatcher, MatcherConfig, Num, BINARY_OPERATORS, UNARY_OPERATORS, UNARY_OP_META,
};

const UNARY_MODE_PARENS: usize = 0;
const UNARY_MODE_ONE: usize = 1;
const UNARY_MODE_TWO: usize = 2;

#[cube]
fn eval_unary_mode(
    #[comptime] mode: usize,
    #[comptime] op1_pos: usize,
    #[comptime] op2_pos: usize,
    v: Num,
) -> Num {
    let mut out = v;
    if comptime!(mode >= UNARY_MODE_ONE) {
        out = gpu_unary_apply_(op1_pos, out);
    }
    if comptime!(mode == UNARY_MODE_TWO) {
        out = gpu_unary_apply_(op2_pos, out);
    }
    out
}

#[cube]
pub(super) fn check_unary_or_parens_leaf_match(
    is_root: bool,
    #[comptime] mode: usize,
    #[comptime] op1_pos: usize,
    #[comptime] op2_pos: usize,
    _goal0: Num,
    v0: Num,
    i: usize,
    cache_out_dims: &[Num],
    src_dims: &[Num],
    src_base: usize,
    src_stride: usize,
    goal: &[Num],
    inputs: &Tensor<Num>,
    final_op_idx: u8,
    er_meta: u32,
    er_vc: u64,
) -> bool {
    let mut ok = true;
    let mut m = GpuMatcher::new();
    if comptime!(MatcherConfig::EXACT_GOAL || MatcherConfig::MATCH_1BY1 || GPU_BUCKETING) {
        ok = m.match_one(0usize, v0, goal, inputs);
    }

    if ok {
        if comptime!(MatcherConfig::MATCH_1BY1) {
            if comptime!(UNROLL_GOAL_DIMS) {
                #[unroll]
                for d in 1usize..comptime!(GOAL_LEN) {
                    if ok {
                        let v = load_outer_dim(
                            is_root,
                            cache_out_dims,
                            src_dims,
                            src_base,
                            src_stride,
                            i,
                            d,
                        );
                        let res = eval_unary_mode(mode, op1_pos, op2_pos, v);
                        if !m.match_one(d, res, goal, inputs) {
                            ok = false;
                        }
                    }
                }
            } else {
                let mut d = 1usize;
                while ok && d < comptime!(GOAL_LEN) {
                    let v = load_outer_dim(
                        is_root,
                        cache_out_dims,
                        src_dims,
                        src_base,
                        src_stride,
                        i,
                        d,
                    );
                    let res = eval_unary_mode(mode, op1_pos, op2_pos, v);
                    if !m.match_one(d, res, goal, inputs) {
                        ok = false;
                    }
                    d += 1usize;
                }
            }
            if ok {
                ok = m.match_final(
                    false,
                    final_op_idx,
                    0u32,
                    er_meta,
                    0u64,
                    er_vc,
                    goal,
                    inputs,
                );
            }
        } else {
            let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
            out_buf[0usize] = v0;
            if comptime!(UNROLL_GOAL_ARRAYS) {
                #[unroll]
                for d in 1usize..comptime!(GOAL_LEN) {
                    let v = load_outer_dim(
                        is_root,
                        cache_out_dims,
                        src_dims,
                        src_base,
                        src_stride,
                        i,
                        d,
                    );
                    out_buf[d] = eval_unary_mode(mode, op1_pos, op2_pos, v);
                }
            } else {
                for d in 1usize..comptime!(GOAL_LEN) {
                    let v = load_outer_dim(
                        is_root,
                        cache_out_dims,
                        src_dims,
                        src_base,
                        src_stride,
                        i,
                        d,
                    );
                    out_buf[d] = eval_unary_mode(mode, op1_pos, op2_pos, v);
                }
            }
            ok = gpu_match_vec(
                &mut out_buf,
                goal,
                inputs,
                false,
                final_op_idx,
                0u32,
                er_meta,
                0u64,
                er_vc,
            );
        }
    }
    ok
}

#[cube]
fn check_unary_leaf_step2(
    is_root: bool,
    #[comptime] op1_pos: usize,
    #[comptime] op2_pos: usize,
    goal0: Num,
    u1_0: Num,
    src_meta: u32,
    src_vc: u64,
    src_id: u32,
    src_level_or_len: u32,
    i: usize,
    cache_out_dims: &[Num],
    src_dims: &[Num],
    src_base: usize,
    src_stride: usize,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let op1_idx = comptime!(OP_UNARY_INDEX_TABLE[op1_pos].raw());
    let op2_idx = comptime!(OP_UNARY_INDEX_TABLE[op2_pos].raw());
    let u2_0 = gpu_unary_apply_(op2_pos, u1_0);
    let step1_meta = pack_meta(
        comptime!(UNARY_OPERATORS[op1_pos].prec),
        op1_idx,
        false,
        meta_ok_before_kw(src_meta),
        true,
        u8::cast_from(src_level_or_len + 1u32),
        src_vc,
    );
    if check_unary_or_parens_leaf_match(
        is_root,
        UNARY_MODE_TWO,
        op1_pos,
        op2_pos,
        goal0,
        u2_0,
        i,
        cache_out_dims,
        src_dims,
        src_base,
        src_stride,
        goal,
        inputs,
        op2_idx,
        step1_meta,
        src_vc,
    ) {
        if is_root {
            record_root_match(
                comptime!(KIND_ROOT_UNARY),
                op1_idx,
                0u32,
                src_id,
                true,
                op2_idx,
                matches,
                match_count,
            );
        } else {
            record_frontier_match(
                src_level_or_len,
                u32::cast_from(i),
                comptime!(KIND_STEP_UNARY),
                op1_idx,
                0u32,
                true,
                op2_idx,
                frontier_traces,
                trace_bases,
                matches,
                match_count,
            );
        }
    }
}

#[cube]
fn check_unary_leaf_step1(
    is_root: bool,
    two_step: bool,
    goal_is_binary: bool,
    #[comptime] unary_leaf_mask: u64,
    #[comptime] op1_pos: usize,
    goal0: Num,
    src_out0: Num,
    src_meta: u32,
    src_vc: u64,
    src_id: u32,
    sprec: u8,
    src_level_or_len: u32,
    i: usize,
    cache_out_dims: &[Num],
    src_dims: &[Num],
    src_base: usize,
    src_stride: usize,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let op1_prec = comptime!(UNARY_OPERATORS[op1_pos].prec);
    let op1_idx = comptime!(OP_UNARY_INDEX_TABLE[op1_pos].raw());
    if sprec >= op1_prec {
        let u1_0 = gpu_unary_apply_(op1_pos, src_out0);
        if goal_is_binary || comptime!(!UNARY_OP_META[op1_pos].is_binary_only) {
            if check_unary_or_parens_leaf_match(
                is_root,
                UNARY_MODE_ONE,
                op1_pos,
                0usize,
                goal0,
                u1_0,
                i,
                cache_out_dims,
                src_dims,
                src_base,
                src_stride,
                goal,
                inputs,
                op1_idx,
                src_meta,
                src_vc,
            ) {
                if is_root {
                    record_root_match(
                        comptime!(KIND_ROOT_UNARY),
                        op1_idx,
                        0u32,
                        src_id,
                        false,
                        0u8,
                        matches,
                        match_count,
                    );
                } else {
                    record_frontier_match(
                        src_level_or_len,
                        u32::cast_from(i),
                        comptime!(KIND_STEP_UNARY),
                        op1_idx,
                        0u32,
                        false,
                        0u8,
                        frontier_traces,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            }
        }
        if two_step {
            dispatch_unary_leaf_step2(
                is_root,
                goal_is_binary,
                unary_leaf_mask,
                op1_pos,
                goal0,
                u1_0,
                src_meta,
                src_vc,
                src_id,
                src_level_or_len,
                i,
                cache_out_dims,
                src_dims,
                src_base,
                src_stride,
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

#[cube]
fn preleaf_unary_tail_check(
    is_root: bool,
    is_bwd: bool,
    #[comptime] op_pos: usize,
    #[comptime] uop_pos: usize,
    _goal0: Num,
    res0_val: Num,
    l_id: u32,
    r_id: u32,
    bin_meta: u32,
    bin_vc: u64,
    left_level_or_len: u32,
    l_base: usize,
    l_stride: usize,
    i: usize,
    r_base: usize,
    r_count: usize,
    j: usize,
    cache_out_dims: &[Num],
    l_dims: &[Num],
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let op_idx = comptime!(OP_BINARY_INDEX_TABLE[op_pos].raw());
    let u_op_idx = comptime!(OP_UNARY_INDEX_TABLE[uop_pos].raw());
    let u0 = gpu_unary_apply_(uop_pos, res0_val);
    let l_is_f = if is_bwd { false } else { !is_root };
    let r_is_f = if is_bwd { !is_root } else { false };
    let lb = if is_bwd { r_base } else { l_base };
    let ls = if is_bwd { r_count } else { l_stride };
    let li = if is_bwd { j } else { i };
    let rb = if is_bwd { l_base } else { r_base };
    let rs = if is_bwd { l_stride } else { r_count };
    let ri = if is_bwd { i } else { j };
    let mut dims_ok = false;
    if comptime!(MatcherConfig::MATCH_1BY1) {
        dims_ok = bin_tail_dims_match_early(
            op_pos,
            true,
            uop_pos,
            l_is_f,
            r_is_f,
            cache_out_dims,
            l_dims,
            lb,
            ls,
            li,
            rb,
            rs,
            ri,
            u0,
            goal,
            inputs,
        );
    } else {
        dims_ok = gpu_dim0_matches(u0, goal, inputs);
    };
    if dims_ok {
        let mut ok = false;
        if comptime!(MatcherConfig::MATCH_1BY1) {
            ok = bin_tail_final_match(true, u_op_idx, 0u32, bin_meta, 0u64, bin_vc, goal, inputs);
        } else {
            ok = check_bin_tail_match(
                op_pos,
                true,
                uop_pos,
                l_is_f,
                r_is_f,
                cache_out_dims,
                l_dims,
                lb,
                ls,
                li,
                rb,
                rs,
                ri,
                u0,
                goal,
                inputs,
                u_op_idx,
                0u32,
                bin_meta,
                0u64,
                bin_vc,
            );
        }
        if ok {
            if is_root {
                let rl = if is_bwd { r_id } else { l_id };
                let rr = if is_bwd { l_id } else { r_id };
                record_root_match(
                    comptime!(KIND_ROOT_BIN),
                    op_idx,
                    rl,
                    rr,
                    true,
                    u_op_idx,
                    matches,
                    match_count,
                );
            } else {
                let sk = if is_bwd {
                    comptime!(KIND_STEP_BIN_L)
                } else {
                    comptime!(KIND_STEP_BIN_R)
                };
                record_frontier_match(
                    left_level_or_len,
                    u32::cast_from(i),
                    sk,
                    op_idx,
                    r_id,
                    true,
                    u_op_idx,
                    frontier_traces,
                    trace_bases,
                    matches,
                    match_count,
                );
            }
        }
    }
}

#[cube]
fn unary_emit_op(
    #[comptime] uop_pos: usize,
    is_root: bool,
    prune_by_hash: bool,
    out_buf: &mut Array<Num>,
    sprec: u8,
    ok_bef: bool,
    req_vars: bool,
    src_meta: u32,
    src_vc: u64,
    src_id: u32,
    src_level_or_len: u32,
    i: usize,
    target_len: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    src_dims: &[Num],
    src_base: usize,
    src_stride: usize,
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
    let uprec = comptime!(UNARY_OPERATORS[uop_pos].prec);
    let op_idx = comptime!(OP_UNARY_INDEX_TABLE[uop_pos].raw());
    if sprec >= uprec {
        if comptime!(UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 0usize..comptime!(GOAL_LEN) {
                let v = load_outer_dim(
                    is_root,
                    cache_out_dims,
                    src_dims,
                    src_base,
                    src_stride,
                    i,
                    d,
                );
                out_buf[d] = gpu_unary_apply_(uop_pos, v);
            }
        } else {
            for d in 0usize..comptime!(GOAL_LEN) {
                let v = load_outer_dim(
                    is_root,
                    cache_out_dims,
                    src_dims,
                    src_base,
                    src_stride,
                    i,
                    d,
                );
                out_buf[d] = gpu_unary_apply_(uop_pos, v);
            }
        }
        if req_vars
            && gpu_match_vec(
                out_buf, goal, inputs, false, op_idx, 0u32, src_meta, 0u64, src_vc,
            )
        {
            if is_root {
                record_root_match(
                    comptime!(KIND_ROOT_UNARY),
                    op_idx,
                    0u32,
                    src_id,
                    false,
                    0u8,
                    matches,
                    match_count,
                );
            } else {
                record_frontier_match_rw(
                    src_level_or_len,
                    u32::cast_from(i),
                    comptime!(KIND_STEP_UNARY),
                    op_idx,
                    0u32,
                    frontier_traces,
                    trace_bases,
                    matches,
                    match_count,
                );
            }
        }
        let mut tr_r = u32::cast_from(i);
        let mut tr_k = u8::cast_from(comptime!(KIND_STEP_UNARY));
        let mut tr_pl = u8::cast_from(src_level_or_len);
        if is_root {
            tr_r = src_id;
            tr_k = comptime!(KIND_ROOT_UNARY);
            tr_pl = 0u8;
        }
        emit_to_frontier(
            out_buf,
            uprec,
            op_idx,
            ok_bef,
            true,
            target_len,
            src_vc,
            0u32,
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

#[cube]
pub(super) fn parens_unary_leaf_op(
    is_root: bool,
    #[comptime] p_op: u8,
    #[comptime] uop_pos: usize,
    goal0: Num,
    src_out0: Num,
    src_vc: u64,
    src_id: u32,
    src_level_or_len: u32,
    i: usize,
    target_len: u32,
    cache_out_dims: &[Num],
    src_dims: &[Num],
    src_base: usize,
    src_stride: usize,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let u_op_idx = comptime!(OP_UNARY_INDEX_TABLE[uop_pos].raw());
    let pu0 = gpu_unary_apply_(uop_pos, src_out0);
    let parens_meta = pack_meta(
        comptime!(OP_INDEX_PARENS.prec()),
        p_op,
        false,
        true,
        true,
        u8::cast_from(target_len),
        src_vc,
    );
    if check_unary_or_parens_leaf_match(
        is_root,
        UNARY_MODE_ONE,
        uop_pos,
        0usize,
        goal0,
        pu0,
        i,
        cache_out_dims,
        src_dims,
        src_base,
        src_stride,
        goal,
        inputs,
        u_op_idx,
        parens_meta,
        src_vc,
    ) {
        if is_root {
            record_root_match(
                comptime!(KIND_ROOT_PARENS),
                p_op,
                0u32,
                src_id,
                true,
                u_op_idx,
                matches,
                match_count,
            );
        } else {
            record_frontier_match(
                src_level_or_len,
                u32::cast_from(i),
                comptime!(KIND_STEP_PARENS),
                p_op,
                0u32,
                true,
                u_op_idx,
                frontier_traces,
                trace_bases,
                matches,
                match_count,
            );
        }
    }
}

macro_rules! gen_gpu_unary_kernel_dispatchers {
    ($([$idx:expr => $_UOp:ty]),* $(,)?) => {
        #[cube]
        fn dispatch_unary_leaf_step2(
            is_root: bool,
            goal_is_binary: bool,
            #[comptime] unary_leaf_mask: u64,
            #[comptime] op1_pos: usize,
            goal0: Num,
            u1_0: Num,
            src_meta: u32,
            src_vc: u64,
            src_id: u32,
            src_level_or_len: u32,
            i: usize,
            cache_out_dims: &[Num],
            src_dims: &[Num],
            src_base: usize,
            src_stride: usize,
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((unary_leaf_mask & (1u64 << ($idx))) != 0u64) {
                    if comptime!(UNARY_OPERATORS[op1_pos].prec >= UNARY_OPERATORS[$idx].prec)
                        && (goal_is_binary || comptime!(!UNARY_OP_META[$idx].is_binary_only))
                    {
                        check_unary_leaf_step2(
                            is_root,
                            op1_pos,
                            comptime!($idx),
                            goal0,
                            u1_0,
                            src_meta,
                            src_vc,
                            src_id,
                            src_level_or_len,
                            i,
                            cache_out_dims,
                            src_dims,
                            src_base,
                            src_stride,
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
        pub(super) fn dispatch_unary_leaf_item(
            is_root: bool,
            two_step: bool,
            goal_is_binary: bool,
            #[comptime] unary_all_mask: u64,
            #[comptime] unary_leaf_mask: u64,
            goal0: Num,
            src_out0: Num,
            src_meta: u32,
            src_vc: u64,
            src_id: u32,
            sprec: u8,
            src_level_or_len: u32,
            i: usize,
            cache_out_dims: &[Num],
            src_dims: &[Num],
            src_base: usize,
            src_stride: usize,
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((unary_all_mask & (1u64 << ($idx))) != 0u64) {
                    if two_step || comptime!((unary_leaf_mask & (1u64 << ($idx))) != 0u64) {
                        check_unary_leaf_step1(
                            is_root,
                            two_step,
                            goal_is_binary,
                            unary_leaf_mask,
                            comptime!($idx),
                            goal0,
                            src_out0,
                            src_meta,
                            src_vc,
                            src_id,
                            sprec,
                            src_level_or_len,
                            i,
                            cache_out_dims,
                            src_dims,
                            src_base,
                            src_stride,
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
        pub(super) fn dispatch_preleaf_unary(
            is_root: bool,
            is_bwd: bool,
            goal_is_binary: bool,
            #[comptime] unary_leaf_mask: u64,
            #[comptime] op_pos: usize,
            goal0: Num,
            res0_val: Num,
            l_id: u32,
            r_id: u32,
            bin_meta: u32,
            bin_vc: u64,
            left_level_or_len: u32,
            l_base: usize,
            l_stride: usize,
            i: usize,
            r_base: usize,
            r_count: usize,
            j: usize,
            cache_out_dims: &[Num],
            l_dims: &[Num],
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((unary_leaf_mask & (1u64 << ($idx))) != 0u64) {
                    if comptime!(BINARY_OPERATORS[op_pos].prec >= UNARY_OPERATORS[$idx].prec)
                        && (goal_is_binary || comptime!(!UNARY_OP_META[$idx].is_binary_only))
                    {
                        preleaf_unary_tail_check(
                            is_root,
                            is_bwd,
                            op_pos,
                            comptime!($idx),
                            goal0,
                            res0_val,
                            l_id,
                            r_id,
                            bin_meta,
                            bin_vc,
                            left_level_or_len,
                            l_base,
                            l_stride,
                            i,
                            r_base,
                            r_count,
                            j,
                            cache_out_dims,
                            l_dims,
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
        fn dispatch_unary_emit(
            #[comptime] unary_all_mask: u64,
            is_root: bool,
            prune_by_hash: bool,
            out_buf: &mut Array<Num>,
            sprec: u8,
            ok_bef: bool,
            req_vars: bool,
            src_meta: u32,
            src_vc: u64,
            src_id: u32,
            src_level_or_len: u32,
            i: usize,
            target_len: u32,
            cache_out_dims: &[Num],
            cache_lvl_info: &[u64],
            hash_bloom: &[u32],
            bloom_word_mask: u32,
            global_hash: &[u64],
            global_hash_mask: u32,
            src_dims: &[Num],
            src_base: usize,
            src_stride: usize,
            goal: &[Num], inputs: &Tensor<Num>,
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
            $(
                if comptime!((unary_all_mask & (1u64 << ($idx))) != 0u64) {
                    unary_emit_op(
                        comptime!($idx),
                        is_root,
                        prune_by_hash,
                        out_buf,
                        sprec,
                        ok_bef,
                        req_vars,
                        src_meta,
                        src_vc,
                        src_id,
                        src_level_or_len,
                        i,
                        target_len,
                        cache_out_dims,
                        cache_lvl_info,
                        hash_bloom,
                        bloom_word_mask,
                        global_hash,
                        global_hash_mask,
                        src_dims,
                        src_base,
                        src_stride,
                        goal, inputs,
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
            )*
        }

        #[cube]
        pub(super) fn dispatch_parens_unary_leaf(
            #[comptime] unary_leaf_mask: u64,
            is_root: bool,
            #[comptime] p_op: u8,
            goal_is_binary: bool,
            goal0: Num,
            src_out0: Num,
            src_vc: u64,
            src_id: u32,
            src_level_or_len: u32,
            i: usize,
            target_len: u32,
            cache_out_dims: &[Num],
            src_dims: &[Num],
            src_base: usize,
            src_stride: usize,
            goal: &[Num], inputs: &Tensor<Num>,
            frontier_traces: &[u32],
            trace_bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((unary_leaf_mask & (1u64 << ($idx))) != 0u64) {
                    if goal_is_binary || comptime!(!UNARY_OP_META[$idx].is_binary_only) {
                        parens_unary_leaf_op(
                            is_root,
                            p_op,
                            comptime!($idx),
                            goal0,
                            src_out0,
                            src_vc,
                            src_id,
                            src_level_or_len,
                            i,
                            target_len,
                            cache_out_dims,
                            src_dims,
                            src_base,
                            src_stride,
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
    };
}

crate::params::for_each_unary_op!(gen_gpu_unary_kernel_dispatchers);

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_zero_u32(buf: &mut [u32]) {
    if UNIT_POS_X == 0u32 && CUBE_POS_X == 0u32 {
        buf[0usize] = 0u32;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_probe_buf(buf: &mut [u32], last_idx: usize, ack: &mut [u32]) {
    if UNIT_POS_X == 0u32 && CUBE_POS_X == 0u32 {
        buf[0usize] = 0u32;
        buf[last_idx] = 0u32;
        ack[0usize] = 1u32;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_unary_leaf(
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    src_dims: &[Num],
    src_meta_buf: &[u32],
    src_vc_buf: &[u64],
    src_level_or_len: u32,
    src_base: usize,
    src_stride: usize,
    src_start: usize,
    src_count: usize,
    src_global_id_base: u32,
    target_len: u32,
    goal: &[Num],
    inputs: &Tensor<Num>,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let is_root = (flags & comptime!(FLAG_IS_ROOT)) != 0u32;
    let two_step = (flags & comptime!(FLAG_TWO_STEP)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;
    let goal0 = goal[0usize];

    let src_end = src_start + src_count;
    let mut i = src_start + (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while i < src_end {
        let src_meta = src_meta_buf[i];
        let src_vc = gpu_load_vc(src_meta, src_vc_buf, i);
        if gpu_can_use_required_vars(src_vc, target_len) && gpu_uses_required_vars(src_vc) {
            let src_out0 = load_src_out0(is_root, cache_out_dims, src_dims, src_base, i);
            let src_id = load_src_id(is_root, src_global_id_base, i);
            let sprec = meta_prec(src_meta);
            dispatch_unary_leaf_item(
                is_root,
                two_step,
                goal_is_binary,
                unary_all_mask,
                unary_leaf_mask,
                goal0,
                src_out0,
                src_meta,
                src_vc,
                src_id,
                sprec,
                src_level_or_len,
                i,
                cache_out_dims,
                src_dims,
                src_base,
                src_stride,
                goal,
                inputs,
                frontier_traces,
                trace_bases,
                matches,
                match_count,
            );
        }
        i += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_unary_emit(
    #[comptime] unary_all_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    src_dims: &[Num],
    src_meta_buf: &[u32],
    src_vc_buf: &[u64],
    src_level_or_len: u32,
    src_base: usize,
    src_stride: usize,
    src_start: usize,
    src_batch: usize,
    src_global_id_base: u32,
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

    while tid < src_batch {
        let i = src_start + tid;
        let src_meta = src_meta_buf[i];
        let src_vc = gpu_load_vc(src_meta, src_vc_buf, i);
        if gpu_can_use_required_vars(src_vc, target_len) {
            let req_vars = gpu_uses_required_vars(src_vc);
            let sprec = meta_prec(src_meta);
            let ok_bef = meta_ok_before_kw(src_meta);
            let mut src_id = 0u32;
            if is_root {
                src_id = src_global_id_base + u32::cast_from(i);
            }

            let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
            dispatch_unary_emit(
                unary_all_mask,
                is_root,
                prune_by_hash,
                &mut out_buf,
                sprec,
                ok_bef,
                req_vars,
                src_meta,
                src_vc,
                src_id,
                src_level_or_len,
                i,
                target_len,
                cache_out_dims,
                cache_lvl_info,
                hash_bloom,
                bloom_word_mask,
                global_hash,
                global_hash_mask,
                src_dims,
                src_base,
                src_stride,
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
        tid += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_parens_unary_leaf(
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    src_dims: &[Num],
    src_meta_buf: &[u32],
    src_vc_buf: &[u64],
    src_level_or_len: u32,
    src_base: usize,
    src_stride: usize,
    src_start: usize,
    src_count: usize,
    src_global_id_base: u32,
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

    let src_end = src_start + src_count;
    let mut i = src_start + (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;
    let p_op = comptime!(OP_INDEX_PARENS.raw());

    while i < src_end {
        let src_meta = src_meta_buf[i];
        let src_vc = gpu_load_vc(src_meta, src_vc_buf, i);
        if gpu_can_use_required_vars(src_vc, target_len)
            && meta_op_idx(src_meta) < p_op
            && gpu_uses_required_vars(src_vc)
        {
            let src_out0 = load_src_out0(is_root, cache_out_dims, src_dims, src_base, i);
            let src_id = load_src_id(is_root, src_global_id_base, i);
            if check_unary_or_parens_leaf_match(
                is_root,
                UNARY_MODE_PARENS,
                0usize,
                0usize,
                goal0,
                src_out0,
                i,
                cache_out_dims,
                src_dims,
                src_base,
                src_stride,
                goal,
                inputs,
                p_op,
                src_meta,
                src_vc,
            ) {
                if is_root {
                    record_root_match(
                        comptime!(KIND_ROOT_PARENS),
                        p_op,
                        0u32,
                        src_id,
                        false,
                        0u8,
                        matches,
                        match_count,
                    );
                } else {
                    record_frontier_match(
                        src_level_or_len,
                        u32::cast_from(i),
                        comptime!(KIND_STEP_PARENS),
                        p_op,
                        0u32,
                        false,
                        0u8,
                        frontier_traces,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            }
            dispatch_parens_unary_leaf(
                unary_leaf_mask,
                is_root,
                p_op,
                goal_is_binary,
                goal0,
                src_out0,
                src_vc,
                src_id,
                src_level_or_len,
                i,
                target_len,
                cache_out_dims,
                src_dims,
                src_base,
                src_stride,
                goal,
                inputs,
                frontier_traces,
                trace_bases,
                matches,
                match_count,
            );
        }
        i += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_parens_emit(
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    src_dims: &[Num],
    src_meta_buf: &[u32],
    src_vc_buf: &[u64],
    src_level_or_len: u32,
    src_base: usize,
    src_stride: usize,
    src_start: usize,
    src_batch: usize,
    src_global_id_base: u32,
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
    let p_op = comptime!(OP_INDEX_PARENS.raw());
    let p_prec = comptime!(OP_INDEX_PARENS.prec());

    while tid < src_batch {
        let i = src_start + tid;
        let src_meta = src_meta_buf[i];
        let src_vc = gpu_load_vc(src_meta, src_vc_buf, i);
        if gpu_can_use_required_vars(src_vc, target_len) && meta_op_idx(src_meta) < p_op {
            let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
            if comptime!(UNROLL_GOAL_ARRAYS) {
                #[unroll]
                for d in 0usize..comptime!(GOAL_LEN) {
                    out_buf[d] = load_outer_dim(
                        is_root,
                        cache_out_dims,
                        src_dims,
                        src_base,
                        src_stride,
                        i,
                        d,
                    );
                }
            } else {
                for d in 0usize..comptime!(GOAL_LEN) {
                    out_buf[d] = load_outer_dim(
                        is_root,
                        cache_out_dims,
                        src_dims,
                        src_base,
                        src_stride,
                        i,
                        d,
                    );
                }
            }
            let mut src_id = 0u32;
            if is_root {
                src_id = src_global_id_base + u32::cast_from(i);
            }
            if gpu_uses_required_vars(src_vc)
                && gpu_match_vec(
                    &mut out_buf,
                    goal,
                    inputs,
                    false,
                    p_op,
                    0u32,
                    src_meta,
                    0u64,
                    src_vc,
                )
            {
                if is_root {
                    record_root_match(
                        comptime!(KIND_ROOT_PARENS),
                        p_op,
                        0u32,
                        src_id,
                        false,
                        0u8,
                        matches,
                        match_count,
                    );
                } else {
                    record_frontier_match_rw(
                        src_level_or_len,
                        u32::cast_from(i),
                        comptime!(KIND_STEP_PARENS),
                        p_op,
                        0u32,
                        frontier_traces,
                        trace_bases,
                        matches,
                        match_count,
                    );
                }
            }
            let mut tr_r = u32::cast_from(i);
            let mut tr_k = u8::cast_from(comptime!(KIND_STEP_PARENS));
            let mut tr_pl = u8::cast_from(src_level_or_len);
            if is_root {
                tr_r = src_id;
                tr_k = comptime!(KIND_ROOT_PARENS);
                tr_pl = 0u8;
            }
            emit_to_frontier(
                &mut out_buf,
                p_prec,
                p_op,
                true,
                true,
                target_len,
                src_vc,
                0u32,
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
        tid += grid_stride;
    }
}
