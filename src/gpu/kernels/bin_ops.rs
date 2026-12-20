#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::super::matcher::*;
use super::super::ops::*;
use super::dispatch::*;
use super::helpers::*;
use super::unary::dispatch_preleaf_unary;
use crate::matcher::Match as _;
use crate::operator::OP_BINARY_INDEX_TABLE;
use crate::params::{Matcher, Num, BINARY_OPERATORS, BINARY_OP_META};

#[cube]
pub(super) fn leaf_fast_dir(
    #[comptime] op_pos: usize,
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
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    if outer_prec_can_pass_op(
        op_pos,
        is_root,
        is_bwd,
        outer_prec,
        outer_level_or_len,
        inner_level,
    ) {
        let st = op_solve_out0(op_pos, is_bwd, outer_out0, goal0);
        if st.cls == comptime!(CLS_TARGETS) && (st.n_targets > 0u32 || st.is_shift_inline) {
            let dim_ok = outer_can_match_all_dims(
                op_pos,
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
                let loop_end = if st.is_shift_inline {
                    comptime!(NUM_BITS)
                } else {
                    st.n_targets
                };
                for ti in 0u32..loop_end {
                    let mut do_probe = !st.is_shift_inline;
                    let mut tgt = Num::from_int(0);
                    if comptime!(BINARY_OP_META[op_pos].has_shift_inline) {
                        if st.is_shift_inline {
                            if op_shift_matches(op_pos, outer_out0, ti, goal0) {
                                tgt = Num::cast_from(ti);
                                do_probe = true;
                            }
                        } else {
                            tgt = if ti == 0u32 {
                                st.t0
                            } else if ti == 1u32 {
                                st.t1
                            } else if ti == 2u32 {
                                st.t2
                            } else {
                                st.t3
                            };
                        }
                    } else {
                        tgt = if ti == 0u32 {
                            st.t0
                        } else if ti == 1u32 {
                            st.t1
                        } else if ti == 2u32 {
                            st.t2
                        } else {
                            st.t3
                        };
                    }
                    if do_probe {
                        let bi = lookup_out0_bucket(
                            inner_bkt_out0,
                            inner_out0_hash,
                            inner_num_buckets,
                            inner_out0_hash_mask,
                            tgt,
                        );
                        if bi >= 0i32 {
                            let r64 = inner_bkt_ranges[bi as usize];
                            check_leaf_bucket(
                                op_pos,
                                is_root,
                                is_bwd,
                                bkt_range_start(r64),
                                bkt_range_len(r64),
                                goal0,
                                outer_meta,
                                outer_vc,
                                outer_id,
                                outer_level_or_len,
                                outer_base,
                                outer_stride,
                                outer_idx,
                                target_len,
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
                }
            }
        }
    }
}

#[cube]
pub(super) fn bucket_scan_eval_op(
    #[comptime] op_pos: usize,
    is_root: bool,
    is_bwd: bool,
    goal0: Num,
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
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let mut skip_tile = false;
    if comptime!(Matcher::EXACT_GOAL && !HAS_ERR) {
        skip_tile = op_tile_can_skip(op_pos, is_bwd, outer_out0, goal0, b_min, b_max);
    }
    if !skip_tile {
        if comptime!(Matcher::EXACT_GOAL && !HAS_ERR && BINARY_OP_META[op_pos].has_tile_early_break)
            && !is_bwd
        {
            let mut bi = 0usize;
            while bi < tile_len {
                let b0 = s_bkt_out0[bi];
                if op_tile_early_break(op_pos, is_bwd, outer_out0, goal0, b0) {
                    bi = tile_len;
                } else {
                    let r0 = gpu_bin_apply_(op_pos, outer_out0, b0);
                    if r0.ok && gpu_dim0_matches(r0.val, goal, inputs) {
                        check_leaf_bucket(
                            op_pos,
                            is_root,
                            is_bwd,
                            s_bkt_start[bi],
                            s_bkt_len[bi],
                            r0.val,
                            outer_meta,
                            outer_vc,
                            outer_id,
                            outer_level_or_len,
                            outer_base,
                            outer_stride,
                            outer_idx,
                            target_len,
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
                    bi += 1usize;
                }
            }
        } else {
            for bi in 0usize..tile_len {
                let b0 = s_bkt_out0[bi];
                let l0 = if is_bwd { b0 } else { outer_out0 };
                let rr0 = if is_bwd { outer_out0 } else { b0 };
                let r0 = gpu_bin_apply_(op_pos, l0, rr0);
                if r0.ok && gpu_dim0_matches(r0.val, goal, inputs) {
                    check_leaf_bucket(
                        op_pos,
                        is_root,
                        is_bwd,
                        s_bkt_start[bi],
                        s_bkt_len[bi],
                        r0.val,
                        outer_meta,
                        outer_vc,
                        outer_id,
                        outer_level_or_len,
                        outer_base,
                        outer_stride,
                        outer_idx,
                        target_len,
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
        }
    }
}

#[cube]
pub(super) fn flat_leaf_eval_op(
    #[comptime] op_pos: usize,
    is_root: bool,
    is_backward: bool,
    _goal0: Num,
    outer_out0: Num,
    outer_meta: u32,
    outer_vc: u64,
    outer_id: u32,
    outer_len: u32,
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
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let op_idx = comptime!(OP_BINARY_INDEX_TABLE[op_pos].raw());
    let l0 = if is_backward { inner_out0 } else { outer_out0 };
    let rr0 = if is_backward { outer_out0 } else { inner_out0 };
    let r0 = gpu_bin_apply_(op_pos, l0, rr0);
    let l_is_f = if is_backward { false } else { !is_root };
    let r_is_f = if is_backward { !is_root } else { false };
    let lb = if is_backward { inner_base } else { outer_base };
    let ls = if is_backward {
        inner_count
    } else {
        outer_stride
    };
    let li = if is_backward { j } else { outer_idx };
    let rb = if is_backward { outer_base } else { inner_base };
    let rs = if is_backward {
        outer_stride
    } else {
        inner_count
    };
    let ri = if is_backward { outer_idx } else { j };
    // Reject on the dimension tile before structural applicability/final
    // matcher state, matching the leaf-bucket fast path.
    let mut dims_ok = false;
    if comptime!(Matcher::MATCH_1BY1) {
        if r0.ok {
            dims_ok = bin_tail_dims_match_early(
                op_pos,
                false,
                0usize,
                l_is_f,
                r_is_f,
                cache_out_dims,
                outer_dims,
                lb,
                ls,
                li,
                rb,
                rs,
                ri,
                r0.val,
                goal,
                inputs,
            );
        }
    } else {
        dims_ok = r0.ok && gpu_dim0_matches(r0.val, goal, inputs);
    };
    if dims_ok {
        let can = if is_backward {
            gpu_bin_can_apply(op_pos, inner_meta, inner_id, outer_meta, outer_id)
        } else {
            gpu_bin_can_apply(op_pos, outer_meta, outer_id, inner_meta, inner_id)
        };
        if can {
            let el_meta = if is_backward { inner_meta } else { outer_meta };
            let er_meta = if is_backward { outer_meta } else { inner_meta };
            let el_vc = if is_backward { inner_vc } else { outer_vc };
            let er_vc = if is_backward { outer_vc } else { inner_vc };
            let mut ok_tail = false;
            if comptime!(Matcher::MATCH_1BY1) {
                ok_tail = bin_tail_final_match(
                    false, op_idx, el_meta, er_meta, el_vc, er_vc, goal, inputs,
                );
            } else {
                ok_tail = check_bin_tail_match(
                    op_pos,
                    false,
                    0usize,
                    l_is_f,
                    r_is_f,
                    cache_out_dims,
                    outer_dims,
                    lb,
                    ls,
                    li,
                    rb,
                    rs,
                    ri,
                    r0.val,
                    goal,
                    inputs,
                    op_idx,
                    el_meta,
                    er_meta,
                    el_vc,
                    er_vc,
                );
            }
            if ok_tail {
                if is_root {
                    let rl = if is_backward { inner_id } else { outer_id };
                    let rr = if is_backward { outer_id } else { inner_id };
                    record_root_match(
                        comptime!(KIND_ROOT_BIN),
                        op_idx,
                        rl,
                        rr,
                        false,
                        0u8,
                        matches,
                        match_count,
                    );
                } else {
                    let step_kind = if is_backward {
                        comptime!(KIND_STEP_BIN_L)
                    } else {
                        comptime!(KIND_STEP_BIN_R)
                    };
                    record_frontier_match(
                        outer_len,
                        u32::cast_from(outer_idx),
                        step_kind,
                        op_idx,
                        inner_id,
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
    }
}

#[cube]
pub(super) fn preleaf_unary_op_dir(
    #[comptime] op_pos: usize,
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
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let op_idx = comptime!(OP_BINARY_INDEX_TABLE[op_pos].raw());
    let can = if is_bwd {
        gpu_bin_can_apply(op_pos, r_meta, r_id, l_meta, l_id)
    } else {
        gpu_bin_can_apply(op_pos, l_meta, l_id, r_meta, r_id)
    };
    if can {
        let l0 = if is_bwd { r0 } else { l_out0 };
        let rr0 = if is_bwd { l_out0 } else { r0 };
        let res0 = gpu_bin_apply_(op_pos, l0, rr0);
        if res0.ok {
            let l_is_f = if is_bwd { false } else { !is_root };
            let r_is_f = if is_bwd { !is_root } else { false };
            let lb = if is_bwd { r_base } else { l_base };
            let ls = if is_bwd { r_count } else { l_stride };
            let li = if is_bwd { j } else { i };
            let rb = if is_bwd { l_base } else { r_base };
            let rs = if is_bwd { l_stride } else { r_count };
            let ri = if is_bwd { i } else { j };
            let mut dims_ok = false;
            if comptime!(Matcher::MATCH_1BY1) {
                dims_ok = bin_tail_dims_match_early(
                    op_pos,
                    false,
                    0usize,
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
                    res0.val,
                    goal,
                    inputs,
                );
            } else {
                dims_ok = gpu_dim0_matches(res0.val, goal, inputs);
            }
            if dims_ok {
                let el_meta = if is_bwd { r_meta } else { l_meta };
                let er_meta = if is_bwd { l_meta } else { r_meta };
                let el_vc = if is_bwd { r_vc } else { l_vc };
                let er_vc = if is_bwd { l_vc } else { r_vc };
                let mut ok = false;
                if comptime!(Matcher::MATCH_1BY1) {
                    ok = bin_tail_final_match(
                        false, op_idx, el_meta, er_meta, el_vc, er_vc, goal, inputs,
                    );
                } else {
                    ok = check_bin_tail_match(
                        op_pos,
                        false,
                        0usize,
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
                        res0.val,
                        goal,
                        inputs,
                        op_idx,
                        el_meta,
                        er_meta,
                        el_vc,
                        er_vc,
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
                            false,
                            0u8,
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
            let ok_bef = if is_bwd {
                meta_ok_before_kw(l_meta)
            } else {
                meta_ok_before_kw(r_meta)
            };
            let ok_aft = if is_bwd {
                meta_ok_after_kw(r_meta)
            } else {
                meta_ok_after_kw(l_meta)
            };
            let bin_vc = l_vc + r_vc;
            let bin_meta = pack_meta(
                comptime!(BINARY_OPERATORS[op_pos].prec),
                op_idx,
                false,
                ok_bef,
                ok_aft,
                u8::cast_from(target_len),
                bin_vc,
            );
            dispatch_preleaf_unary(
                is_root,
                is_bwd,
                goal_is_binary,
                unary_leaf_mask,
                op_pos,
                goal0,
                res0.val,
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

#[derive(CubeType, Clone, Copy)]
pub(super) struct NonleafEvalInfo {
    pub ok: bool,
    pub prec: u8,
    pub op_idx: u8,
}

#[cube]
pub(super) fn eval_nonleaf_op_vec(
    #[comptime] op_pos: usize,
    is_root: bool,
    is_bwd: bool,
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
    let mut ok_all = true;
    let swap = is_bwd && comptime!(!BINARY_OPERATORS[op_pos].commutative);

    if comptime!(!HAS_ERR && !BINARY_OP_META[op_pos].can_fail) {
        if comptime!(UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 0usize..comptime!(GOAL_LEN) {
                let lv =
                    load_outer_dim(is_root, cache_out_dims, l_dims, l_base, l_stride, l_idx, d);
                let rv = cache_out_dims[r_base + d * r_stride + r_idx];
                let lo = if swap { rv } else { lv };
                let ro = if swap { lv } else { rv };
                out_buf[d] = op_apply_raw(op_pos, lo, ro).val;
            }
        } else {
            for d in 0usize..comptime!(GOAL_LEN) {
                let lv =
                    load_outer_dim(is_root, cache_out_dims, l_dims, l_base, l_stride, l_idx, d);
                let rv = cache_out_dims[r_base + d * r_stride + r_idx];
                let lo = if swap { rv } else { lv };
                let ro = if swap { lv } else { rv };
                out_buf[d] = op_apply_raw(op_pos, lo, ro).val;
            }
        }
    } else {
        let mut d = 0usize;
        while ok_all && d < comptime!(GOAL_LEN) {
            let lv = load_outer_dim(is_root, cache_out_dims, l_dims, l_base, l_stride, l_idx, d);
            let rv = cache_out_dims[r_base + d * r_stride + r_idx];
            let lo = if swap { rv } else { lv };
            let ro = if swap { lv } else { rv };
            let res = gpu_bin_apply_(op_pos, lo, ro);
            if !res.ok {
                ok_all = false;
            } else {
                out_buf[d] = res.val;
            }
            d += 1usize;
        }
    }

    NonleafEvalInfo {
        ok: ok_all,
        prec: comptime!(BINARY_OPERATORS[op_pos].prec),
        op_idx: comptime!(OP_BINARY_INDEX_TABLE[op_pos].raw()),
    }
}
