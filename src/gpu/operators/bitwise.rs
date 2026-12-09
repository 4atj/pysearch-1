#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::{gpu_false, gpu_true, GpuBinaryOp};
use crate::gpu::ops::{
    arith_shr, solved_bucket_scan, solved_one, BinResult, SolvedTargets, UNum, CLS_BUCKET_SCAN,
    CLS_TARGETS, IS_SIGNED, NUM_BITS,
};
use crate::operator::*;
use crate::params::Num;

#[cube]
impl GpuBinaryOp for OpBitOr {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: Num::cast_from(UNum::cast_from(l) | UNum::cast_from(r)),
        }
    }
    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let uf = UNum::cast_from(fixed);
        let ug = UNum::cast_from(goal0);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut n_targets = 0u32;
        let mut t0 = zero;
        let mut t1 = zero;
        if (uf & !ug) == UNum::from_int(0) {
            let need = ug & !uf;
            let free_bits = uf & ug;
            if free_bits.count_ones() <= 1u32 {
                t0 = Num::cast_from(need | free_bits);
                if free_bits == UNum::from_int(0) {
                    n_targets = 1u32;
                } else {
                    t1 = Num::cast_from(need);
                    n_targets = 2u32;
                }
            } else {
                cls = comptime!(CLS_BUCKET_SCAN);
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
    fn gpu_outer_dim_ok(_b: bool, xo: Num, g: Num) -> bool {
        (UNum::cast_from(xo) & !UNum::cast_from(g)) == UNum::from_int(0)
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
impl GpuBinaryOp for OpBitXor {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: Num::cast_from(UNum::cast_from(l) ^ UNum::cast_from(r)),
        }
    }
    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        solved_one(Num::cast_from(
            UNum::cast_from(goal0) ^ UNum::cast_from(fixed),
        ))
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
impl GpuBinaryOp for OpBitAnd {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: Num::cast_from(UNum::cast_from(l) & UNum::cast_from(r)),
        }
    }
    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let uf = UNum::cast_from(fixed);
        let ug = UNum::cast_from(goal0);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        if (!uf & ug) == UNum::from_int(0) {
            cls = comptime!(CLS_BUCKET_SCAN);
        }
        SolvedTargets {
            cls,
            is_shift_inline: false,
            n_targets: 0u32,
            t0: zero,
            t1: zero,
            t2: zero,
            t3: zero,
        }
    }
    fn gpu_outer_dim_ok(_b: bool, xo: Num, g: Num) -> bool {
        (!UNum::cast_from(xo) & UNum::cast_from(g)) == UNum::from_int(0)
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
impl GpuBinaryOp for OpBitShl {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let ul = UNum::cast_from(l);
        let ur = UNum::cast_from(r);
        let mut neg_r = false;
        if comptime!(IS_SIGNED) {
            neg_r = r < zero;
        }
        let mut ok = true;
        let mut val = zero;
        if neg_r || ur >= UNum::cast_from(comptime!(NUM_BITS)) {
            ok = false;
        } else {
            val = Num::cast_from(ul << ur);
        }
        BinResult { ok, val }
    }
    fn gpu_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let uf = UNum::cast_from(fixed);
        let ug = UNum::cast_from(goal0);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut is_shift_inline = false;
        let mut n_targets = 0u32;
        let mut t0 = zero;
        let mut t1 = zero;
        if !is_backward {
            if fixed == zero {
                if goal0 == zero {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            } else {
                is_shift_inline = true;
            }
        } else {
            let mut neg_f = false;
            if comptime!(IS_SIGNED) {
                neg_f = fixed < zero;
            }
            if !neg_f && uf < UNum::cast_from(comptime!(NUM_BITS)) {
                let sh = u32::cast_from(uf);
                if sh == 0u32 {
                    t0 = goal0;
                    n_targets = 1u32;
                } else {
                    let mask = (UNum::from_int(1) << UNum::cast_from(sh)) - UNum::from_int(1);
                    if (ug & mask) == UNum::from_int(0) {
                        if sh <= 1u32 {
                            let rem_bits = comptime!(NUM_BITS) - sh;
                            let x0 = ug >> UNum::cast_from(sh);
                            let step = UNum::from_int(1) << UNum::cast_from(rem_bits);
                            t0 = Num::cast_from(x0);
                            t1 = Num::cast_from(x0 + step);
                            n_targets = 2u32;
                        } else {
                            cls = comptime!(CLS_BUCKET_SCAN);
                        }
                    }
                }
            }
        }
        SolvedTargets {
            cls,
            is_shift_inline,
            n_targets,
            t0,
            t1,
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
    fn gpu_shift_matches(fixed: Num, shift: u32, goal0: Num) -> bool {
        Num::cast_from(UNum::cast_from(fixed) << UNum::cast_from(shift)) == goal0
    }
}

#[cube]
impl GpuBinaryOp for OpBitShlWrap {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let ul = UNum::cast_from(l);
        let ur = UNum::cast_from(r);
        BinResult {
            ok: true,
            val: Num::cast_from(ul << (ur & UNum::cast_from(comptime!(NUM_BITS - 1)))),
        }
    }
    fn gpu_solve_out0(_b: bool, _f: Num, _g: Num) -> SolvedTargets {
        solved_bucket_scan()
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
impl GpuBinaryOp for OpBitShr {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let ur = UNum::cast_from(r);
        let mut neg_r = false;
        if comptime!(IS_SIGNED) {
            neg_r = r < zero;
        }
        let mut ok = true;
        let mut val = zero;
        if neg_r {
            ok = false;
        } else {
            let sh = if ur >= UNum::cast_from(comptime!(NUM_BITS)) {
                comptime!(NUM_BITS - 1)
            } else {
                u32::cast_from(ur)
            };
            val = arith_shr(l, sh);
        }
        BinResult { ok, val }
    }
    fn gpu_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut is_shift_inline = false;
        if !is_backward {
            if arith_shr(fixed, comptime!(NUM_BITS - 1)) == goal0 {
                cls = comptime!(CLS_BUCKET_SCAN);
            } else {
                is_shift_inline = true;
            }
        } else {
            let mut neg_f = false;
            if comptime!(IS_SIGNED) {
                neg_f = fixed < zero;
            }
            if !neg_f {
                cls = comptime!(CLS_BUCKET_SCAN);
            }
        }
        SolvedTargets {
            cls,
            is_shift_inline,
            n_targets: 0u32,
            t0: zero,
            t1: zero,
            t2: zero,
            t3: zero,
        }
    }
    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        _f: Num,
        _g: Num,
        _mn: Num,
        b_max: Num,
    ) -> bool {
        let mut skip = false;
        if !is_backward {
            skip = b_max < Num::from_int(0);
        }
        skip
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(fixed: Num, shift: u32, goal0: Num) -> bool {
        shift < comptime!(NUM_BITS - 1) && arith_shr(fixed, shift) == goal0
    }
}

#[cube]
impl GpuBinaryOp for OpBitShrWrap {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: arith_shr(
                l,
                u32::cast_from(UNum::cast_from(r)) & comptime!(NUM_BITS - 1),
            ),
        }
    }
    fn gpu_solve_out0(_b: bool, _f: Num, _g: Num) -> SolvedTargets {
        solved_bucket_scan()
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
