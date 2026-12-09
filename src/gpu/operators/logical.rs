#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::{gpu_false, gpu_true, GpuBinaryOp};
use crate::gpu::ops::{
    meta_ok_after_kw, meta_ok_before_kw, BinResult, SolvedTargets, CLS_BUCKET_SCAN, CLS_TARGETS,
    ERR_VAL, HAS_ERR,
};
use crate::operator::*;
use crate::params::Num;

// -----------------------------------------------------------------------------
// Shared `or` / `and` GPU Helpers (compiled once)
// -----------------------------------------------------------------------------

#[cube]
fn or_apply_raw(l: Num, r: Num) -> BinResult {
    let zero = Num::from_int(0);
    BinResult {
        ok: true,
        val: if l != zero { l } else { r },
    }
}

#[cube]
fn or_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
    let zero = Num::from_int(0);
    let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
    let mut n_targets = 0u32;
    let mut t0 = zero;
    let mut t1 = zero;
    if !is_backward {
        if fixed == zero {
            t0 = goal0;
            n_targets = 1u32;
        } else if fixed == goal0 {
            cls = comptime!(CLS_BUCKET_SCAN);
        }
    } else if goal0 == zero {
        if fixed == zero {
            t0 = zero;
            n_targets = 1u32;
        }
    } else {
        t0 = goal0;
        if fixed == goal0 {
            t1 = zero;
            n_targets = 2u32;
        } else {
            n_targets = 1u32;
        }
    }
    SolvedTargets {
        cls,
        is_shift_inline: false,
        n_targets,
        t0,
        t1,
        t2: zero,
        t3: zero,
    }
}

#[cube]
fn or_outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
    let zero = Num::from_int(0);
    let mut ok = true;
    if !is_backward {
        ok = xo == zero || xo == g;
    }
    ok
}

#[cube]
fn and_apply_raw(l: Num, r: Num) -> BinResult {
    let zero = Num::from_int(0);
    BinResult {
        ok: true,
        val: if l != zero { r } else { l },
    }
}

#[cube]
fn and_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
    let zero = Num::from_int(0);
    let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
    let mut n_targets = 0u32;
    let mut t0 = zero;
    if !is_backward {
        if fixed == zero {
            if goal0 == zero {
                cls = comptime!(CLS_BUCKET_SCAN);
            }
        } else {
            t0 = goal0;
            n_targets = 1u32;
        }
    } else if goal0 == zero {
        if fixed == zero {
            cls = comptime!(CLS_BUCKET_SCAN);
        } else {
            t0 = zero;
            n_targets = 1u32;
        }
    } else if fixed == goal0 {
        cls = comptime!(CLS_BUCKET_SCAN);
    }
    SolvedTargets {
        cls,
        is_shift_inline: false,
        n_targets,
        t0,
        t1: zero,
        t2: zero,
        t3: zero,
    }
}

#[cube]
fn and_outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
    let zero = Num::from_int(0);
    if !is_backward {
        xo != zero || g == zero
    } else {
        g == zero || xo == g
    }
}

// -----------------------------------------------------------------------------
// Implementations
// -----------------------------------------------------------------------------

#[cube]
impl GpuBinaryOp for OpOr {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        meta_ok_before_kw(l) && meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        or_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        or_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        or_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpSpaceOr {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        !meta_ok_before_kw(l) && meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        or_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        or_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        or_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpOrSpace {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        meta_ok_before_kw(l) && !meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        or_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        or_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        or_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpSpaceOrSpace {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        !meta_ok_before_kw(l) && !meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        or_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        or_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        or_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpOrSymbol {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        or_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        or_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        or_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpOrLogical {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }

    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let mut r_is_err = false;
        if comptime!(HAS_ERR) {
            r_is_err = l == zero && r == comptime!(ERR_VAL);
        }
        let mut ok = true;
        let mut val = zero;
        if r_is_err {
            ok = false;
        } else {
            val = if l != zero || r != zero { one } else { zero };
        }
        BinResult { ok, val }
    }

    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut n_targets = 0u32;
        let mut t0 = zero;
        if goal0 == zero || goal0 == one {
            if fixed != zero {
                if goal0 == one {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            } else if goal0 == zero {
                t0 = zero;
                n_targets = 1u32;
            } else {
                cls = comptime!(CLS_BUCKET_SCAN);
            }
        }
        SolvedTargets {
            cls,
            is_shift_inline: false,
            n_targets,
            t0,
            t1: zero,
            t2: zero,
            t3: zero,
        }
    }

    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpAnd {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        meta_ok_before_kw(l) && meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        and_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        and_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        and_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpSpaceAnd {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        !meta_ok_before_kw(l) && meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        and_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        and_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        and_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpAndSpace {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        meta_ok_before_kw(l) && !meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        and_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        and_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        and_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpSpaceAndSpace {
    fn gpu_can_apply(l: u32, r: u32) -> bool {
        !meta_ok_before_kw(l) && !meta_ok_after_kw(r)
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        and_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        and_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        and_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpAndSymbol {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        and_apply_raw(l, r)
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        and_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        and_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpAndLogical {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }

    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let mut r_is_err = false;
        if comptime!(HAS_ERR) {
            r_is_err = l != zero && r == comptime!(ERR_VAL);
        }
        let mut ok = true;
        let mut val = zero;
        if r_is_err {
            ok = false;
        } else {
            val = if l != zero && r != zero { one } else { zero };
        }
        BinResult { ok, val }
    }

    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut n_targets = 0u32;
        let mut t0 = zero;
        if goal0 == zero || goal0 == one {
            if fixed == zero {
                if goal0 == zero {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            } else if goal0 == zero {
                t0 = zero;
                n_targets = 1u32;
            } else {
                cls = comptime!(CLS_BUCKET_SCAN);
            }
        }
        SolvedTargets {
            cls,
            is_shift_inline: false,
            n_targets,
            t0,
            t1: zero,
            t2: zero,
            t3: zero,
        }
    }

    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(_b: bool, _f: Num, _g: Num, _mn: Num, _mx: Num) -> bool {
        gpu_false()
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}
