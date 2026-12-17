#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::super::operators::*;
use super::super::ops::*;
use crate::operator::*;
use crate::params::*;

macro_rules! gen_gpu_bin_micro_dispatchers {
    ($([$idx:expr => $Op:ty]),* $(,)?) => {
        #[cube]
        pub(super) fn gpu_bin_can_apply(
            #[comptime] op_pos: usize,
            el_meta: u32,
            el_id: u32,
            er_meta: u32,
            er_id: u32,
        ) -> bool {
            let mut kw_ok = false;
            $(
                if comptime!(op_pos == ($idx)) {
                    kw_ok = <$Op as GpuBinaryOp>::gpu_can_apply(el_meta, er_meta);
                }
            )*
            let mut ok = false;
            if kw_ok {
                let lp = meta_prec(el_meta);
                let rp = meta_prec(er_meta);
                let prec = comptime!(BINARY_OPERATORS[op_pos].prec);
                if comptime!(BINARY_OPERATORS[op_pos].commutative) {
                    if comptime!(BINARY_OPERATORS[op_pos].right_assoc) {
                        ok = lp > prec && ((rp > prec && el_id <= er_id) || rp == prec);
                    } else {
                        ok = rp > prec && ((lp > prec && el_id <= er_id) || lp == prec);
                    }
                } else if comptime!(BINARY_OPERATORS[op_pos].right_assoc) {
                    ok = lp > prec && rp >= prec;
                } else {
                    ok = lp >= prec && rp > prec;
                }
            }
            ok
        }

        #[cube]
        pub(super) fn op_apply_raw(#[comptime] op_pos: usize, l: Num, r: Num) -> BinResult {
            let mut ok = false;
            let mut val = Num::from_int(0);
            $(
                if comptime!(op_pos == ($idx)) {
                    let res = <$Op as GpuBinaryOp>::gpu_apply_raw(l, r);
                    ok = res.ok;
                    val = res.val;
                }
            )*
            BinResult { ok, val }
        }

        #[cube]
        pub(super) fn op_solve_out0(
            #[comptime] op_pos: usize,
            is_backward: bool,
            fixed: Num,
            goal0: Num,
        ) -> SolvedTargets {
            let zero = Num::from_int(0);
            let mut cls = 0u32;
            let mut is_shift_inline = false;
            let mut n_targets = 0u32;
            let mut t0 = zero;
            let mut t1 = zero;
            let mut t2 = zero;
            let mut t3 = zero;
            let mut use_op = true;
            if comptime!(HAS_ERR) {
                let err = comptime!(ERR_VAL);
                if fixed == err || goal0 == err {
                    cls = comptime!(CLS_BUCKET_SCAN);
                    use_op = false;
                }
            }
            if use_op {
                $(
                    if comptime!(op_pos == ($idx)) {
                        let st = <$Op as GpuBinaryOp>::gpu_solve_out0(is_backward, fixed, goal0);
                        cls = st.cls;
                        is_shift_inline = st.is_shift_inline;
                        n_targets = st.n_targets;
                        t0 = st.t0;
                        t1 = st.t1;
                        t2 = st.t2;
                        t3 = st.t3;
                    }
                )*
            }
            SolvedTargets {
                cls,
                is_shift_inline,
                n_targets,
                t0,
                t1,
                t2,
                t3,
            }
        }

        #[cube]
        pub(super) fn op_outer_dim_ok(
            #[comptime] op_pos: usize,
            is_backward: bool,
            xo: Num,
            g: Num,
        ) -> bool {
            let mut ok = true;
            $(
                if comptime!(<$Op as BinaryOpSpec>::NEEDS_OUTER_ALL_DIMS && op_pos == ($idx)) {
                    ok = <$Op as GpuBinaryOp>::gpu_outer_dim_ok(is_backward, xo, g);
                }
            )*
            ok
        }

        #[cube]
        pub(super) fn op_tile_can_skip(
            #[comptime] op_pos: usize,
            is_backward: bool,
            fixed: Num,
            goal0: Num,
            b_min: Num,
            b_max: Num,
        ) -> bool {
            let mut skip = false;
            $(
                if comptime!(op_pos == ($idx)) {
                    skip = <$Op as GpuBinaryOp>::gpu_tile_can_skip(
                        is_backward,
                        fixed,
                        goal0,
                        b_min,
                        b_max,
                    );
                }
            )*
            skip
        }

        #[cube]
        pub(super) fn op_tile_early_break(
            #[comptime] op_pos: usize,
            is_backward: bool,
            outer_out0: Num,
            goal0: Num,
            b0: Num,
        ) -> bool {
            let mut brk = false;
            $(
                if comptime!(<$Op as BinaryOpSpec>::HAS_TILE_EARLY_BREAK && op_pos == ($idx)) {
                    brk = <$Op as GpuBinaryOp>::gpu_tile_early_break(
                        is_backward,
                        outer_out0,
                        goal0,
                        b0,
                    );
                }
            )*
            brk
        }

        #[cube]
        pub(super) fn op_shift_matches(
            #[comptime] op_pos: usize,
            fixed: Num,
            shift: u32,
            goal0: Num,
        ) -> bool {
            let mut m = false;
            $(
                if comptime!(<$Op as BinaryOpSpec>::HAS_SHIFT_INLINE && op_pos == ($idx)) {
                    m = <$Op as GpuBinaryOp>::gpu_shift_matches(fixed, shift, goal0);
                }
            )*
            m
        }
    };
}

macro_rules! gen_gpu_unary_micro_dispatchers {
    ($([$idx:expr => $UOp:ty]),* $(,)?) => {
        #[cube]
        pub(super) fn uop_apply_raw(#[comptime] uop_pos: usize, x: Num) -> Num {
            let mut out = x;
            $(
                if comptime!(uop_pos == ($idx)) {
                    out = <$UOp as GpuUnaryOp>::gpu_apply_raw(x);
                }
            )*
            out
        }
    };
}

crate::params::for_each_binary_op!(gen_gpu_bin_micro_dispatchers);
crate::params::for_each_unary_op!(gen_gpu_unary_micro_dispatchers);

#[cube]
pub(super) fn outer_prec_can_pass_op(
    #[comptime] op_pos: usize,
    is_root: bool,
    is_backward: bool,
    outer_prec: u8,
    outer_level: u32,
    inner_level: u32,
) -> bool {
    outer_prec_can_pass(
        comptime!(BINARY_OPERATORS[op_pos].prec),
        comptime!(BINARY_OPERATORS[op_pos].commutative),
        comptime!(BINARY_OPERATORS[op_pos].right_assoc),
        is_root,
        is_backward,
        outer_prec,
        outer_level,
        inner_level,
    )
}

#[cube]
pub(super) fn gpu_bin_apply_(#[comptime] op_pos: usize, l: Num, r: Num) -> BinResult {
    let err = comptime!(ERR_VAL);
    let mut ok = true;
    let mut val = Num::from_int(0);
    if comptime!(HAS_ERR) {
        let mut r_is_err = false;
        if comptime!(!BINARY_OPERATORS[op_pos].short_circuit) {
            r_is_err = r == err;
        }
        if l == err || r_is_err {
            val = err;
        } else {
            let res = op_apply_raw(op_pos, l, r);
            val = if res.ok { res.val } else { err };
        }
    } else {
        let res = op_apply_raw(op_pos, l, r);
        ok = res.ok;
        val = res.val;
    }
    BinResult { ok, val }
}

#[cube]
pub(super) fn gpu_unary_apply_(#[comptime] uop_pos: usize, x: Num) -> Num {
    if comptime!(HAS_ERR) {
        let err = comptime!(ERR_VAL);
        if x == err {
            err
        } else {
            uop_apply_raw(uop_pos, x)
        }
    } else {
        uop_apply_raw(uop_pos, x)
    }
}

#[cube]
pub(super) fn outer_can_match_all_dims(
    #[comptime] op_pos: usize,
    is_root: bool,
    is_backward: bool,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    outer_base: usize,
    outer_stride: usize,
    outer_idx: usize,
    goal: &[Num],
) -> bool {
    let mut ok = true;
    if comptime!(BINARY_OP_META[op_pos].needs_outer_all_dims) {
        let err = comptime!(ERR_VAL);
        if comptime!(UNROLL_GOAL_DIMS) {
            #[unroll]
            for d in 1usize..comptime!(GOAL_LEN) {
                if ok {
                    let xo = if is_root {
                        cache_out_dims[outer_base + d * outer_stride + outer_idx]
                    } else {
                        outer_dims[d * outer_stride + outer_idx]
                    };
                    let g = goal[d];
                    let mut skip_err = false;
                    if comptime!(HAS_ERR) {
                        skip_err = xo == err || g == err;
                    }
                    if !skip_err && !op_outer_dim_ok(op_pos, is_backward, xo, g) {
                        ok = false;
                    }
                }
            }
        } else {
            let mut d = 1usize;
            while ok && d < comptime!(GOAL_LEN) {
                let xo = if is_root {
                    cache_out_dims[outer_base + d * outer_stride + outer_idx]
                } else {
                    outer_dims[d * outer_stride + outer_idx]
                };
                let g = goal[d];
                let mut skip_err = false;
                if comptime!(HAS_ERR) {
                    skip_err = xo == err || g == err;
                }
                if !skip_err && !op_outer_dim_ok(op_pos, is_backward, xo, g) {
                    ok = false;
                }
                d += 1usize;
            }
        }
    }
    ok
}
