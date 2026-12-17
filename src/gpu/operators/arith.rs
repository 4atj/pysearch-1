#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::{gpu_false, gpu_true, GpuBinaryOp};
use crate::gpu::ops::{
    checked_mul_num, mod_inv_pow2, solved_bucket_scan, solved_one, BinResult, SolvedTargets, UNum,
    CLS_BUCKET_SCAN, CLS_TARGETS, IS_SIGNED, NUM_BITS,
};
use crate::operator::*;
use crate::params::Num;

#[cube]
fn div_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
    let zero = Num::from_int(0);
    let mut cls = u32::cast_from(comptime!(CLS_BUCKET_SCAN));
    if !is_backward {
        if goal0 != zero && fixed == zero {
            cls = comptime!(CLS_TARGETS);
        }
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

#[cube]
fn div_outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
    let zero = Num::from_int(0);
    let mut ok = true;
    if !is_backward {
        ok = !(g != zero && xo == zero);
    }
    ok
}

#[cube]
impl GpuBinaryOp for OpAdd {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: Num::cast_from(UNum::cast_from(l) + UNum::cast_from(r)),
        }
    }
    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        solved_one(Num::cast_from(
            UNum::cast_from(goal0) - UNum::cast_from(fixed),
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
impl GpuBinaryOp for OpSub {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: Num::cast_from(UNum::cast_from(l) - UNum::cast_from(r)),
        }
    }
    fn gpu_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let uf = UNum::cast_from(fixed);
        let ug = UNum::cast_from(goal0);
        let mut diff = uf - ug;
        if is_backward {
            diff = ug + uf;
        }
        solved_one(Num::cast_from(diff))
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
impl GpuBinaryOp for OpMul {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: Num::cast_from(UNum::cast_from(l) * UNum::cast_from(r)),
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
        let mut t2 = zero;
        let mut t3 = zero;
        if fixed == zero {
            if goal0 == zero {
                cls = comptime!(CLS_BUCKET_SCAN);
            }
        } else {
            let k = uf.trailing_zeros();
            let mask = if k == 0u32 {
                UNum::from_int(0)
            } else {
                (UNum::from_int(1) << UNum::cast_from(k)) - UNum::from_int(1)
            };
            if (ug & mask) == UNum::from_int(0) {
                if k <= 2u32 {
                    let odd = uf >> UNum::cast_from(k);
                    let g_s = ug >> UNum::cast_from(k);
                    let inv = mod_inv_pow2(odd);
                    let rem_bits = comptime!(NUM_BITS) - k;
                    let rem_mask = if k == 0u32 {
                        !UNum::from_int(0)
                    } else {
                        (UNum::from_int(1) << UNum::cast_from(rem_bits)) - UNum::from_int(1)
                    };
                    let x0 = (g_s * inv) & rem_mask;
                    let step = if k == 0u32 {
                        UNum::from_int(0)
                    } else {
                        UNum::from_int(1) << UNum::cast_from(rem_bits)
                    };
                    n_targets = 1u32 << k;
                    t0 = Num::cast_from(x0);
                    t1 = Num::cast_from(x0 + step);
                    t2 = Num::cast_from(x0 + step * UNum::from_int(2));
                    t3 = Num::cast_from(x0 + step * UNum::from_int(3));
                } else {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            }
        }
        SolvedTargets {
            cls,
            is_shift_inline: false,
            n_targets,
            t0,
            t1,
            t2,
            t3,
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
impl GpuBinaryOp for OpModFloor {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let mut min_ovf = false;
        if comptime!(IS_SIGNED) {
            min_ovf = l == Num::min_value() && r == Num::from_int(-1);
        }
        let mut ok = true;
        let mut val = zero;
        if r == zero || min_ovf {
            ok = false;
        } else if comptime!(IS_SIGNED) {
            let mut rem = l % r;
            if rem != zero && ((rem < zero && r > zero) || (rem > zero && r < zero)) {
                rem += r;
            }
            val = rem;
        } else {
            val = l % r;
        }
        BinResult { ok, val }
    }
    fn gpu_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let mut cls = u32::cast_from(comptime!(CLS_BUCKET_SCAN));
        if !is_backward {
            if goal0 > zero && fixed >= zero && fixed < goal0 {
                cls = comptime!(CLS_TARGETS);
            }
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
    fn gpu_outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool {
        let zero = Num::from_int(0);
        let mut ok = true;
        if !is_backward {
            ok = !(g > zero && xo >= zero && xo < g);
        }
        ok
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool {
        let zero = Num::from_int(0);
        let mut skip = false;
        if !is_backward {
            if goal0 > zero {
                skip = b_max <= goal0 || (fixed > goal0 && b_min > (fixed - goal0));
            } else if comptime!(IS_SIGNED) {
                skip = goal0 < zero && b_min >= zero;
            }
        }
        skip
    }
    fn gpu_tile_early_break(is_backward: bool, outer_out0: Num, goal0: Num, b0: Num) -> bool {
        let zero = Num::from_int(0);
        let mut brk = false;
        if !is_backward {
            brk = goal0 > zero && outer_out0 > goal0 && b0 > (outer_out0 - goal0);
        }
        brk
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpModTrunc {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let mut min_ovf = false;
        if comptime!(IS_SIGNED) {
            min_ovf = l == Num::min_value() && r == Num::from_int(-1);
        }
        let mut ok = true;
        let mut val = zero;
        if r == zero || min_ovf {
            ok = false;
        } else {
            val = l % r;
        }
        BinResult { ok, val }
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
impl GpuBinaryOp for OpDivFloor {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let mut min_ovf = false;
        if comptime!(IS_SIGNED) {
            min_ovf = l == Num::min_value() && r == Num::from_int(-1);
        }
        let mut ok = true;
        let mut val = zero;
        if r == zero || min_ovf {
            ok = false;
        } else if comptime!(IS_SIGNED) {
            let mut q = l / r;
            let rem = l % r;
            if rem != zero && ((rem < zero && r > zero) || (rem > zero && r < zero)) {
                q -= one;
            }
            val = q;
        } else {
            val = l / r;
        }
        BinResult { ok, val }
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        div_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        div_outer_dim_ok(b, xo, g)
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool {
        let zero = Num::from_int(0);
        let mut skip = false;
        if !is_backward {
            if goal0 > zero && fixed > zero {
                let ul = UNum::cast_from(fixed);
                let ug = UNum::cast_from(goal0);
                let mut r_min = Num::from_int(1);
                let mut denom_ovf = false;
                if comptime!(!IS_SIGNED) {
                    denom_ovf = ug == !UNum::from_int(0);
                }
                if !denom_ovf {
                    r_min = Num::cast_from(ul / (ug + UNum::from_int(1)) + UNum::from_int(1));
                }
                let r_max = Num::cast_from(ul / ug);
                skip = b_max < r_min || b_min > r_max;
            }
        }
        skip
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpDivTrunc {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let mut min_ovf = false;
        if comptime!(IS_SIGNED) {
            min_ovf = l == Num::min_value() && r == Num::from_int(-1);
        }
        let mut ok = true;
        let mut val = zero;
        if r == zero || min_ovf {
            ok = false;
        } else {
            val = l / r;
        }
        BinResult { ok, val }
    }
    fn gpu_solve_out0(b: bool, f: Num, g: Num) -> SolvedTargets {
        div_solve_out0(b, f, g)
    }
    fn gpu_outer_dim_ok(b: bool, xo: Num, g: Num) -> bool {
        div_outer_dim_ok(b, xo, g)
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
impl GpuBinaryOp for OpGcd {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let mut ua = UNum::cast_from(l);
        let mut ub = UNum::cast_from(r);
        if comptime!(IS_SIGNED) {
            if l < zero {
                ua = UNum::from_int(0) - ua;
            }
            if r < zero {
                ub = UNum::from_int(0) - ub;
            }
        }
        while ub != UNum::from_int(0) {
            let t = ua % ub;
            ua = ub;
            ub = t;
        }
        BinResult {
            ok: true,
            val: Num::cast_from(ua),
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
impl GpuBinaryOp for OpExp {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let ur = UNum::cast_from(r);
        let mut neg_r = false;
        if comptime!(IS_SIGNED) {
            neg_r = r < zero;
        }
        let mut ok = true;
        let mut val = zero;
        if neg_r || u64::cast_from(ur) > 0xFFFF_FFFFu64 {
            ok = false;
        } else {
            let mut exp = u32::cast_from(ur);
            let mut base = l;
            let mut res = one;
            while ok && exp > 0u32 {
                if (exp & 1u32) != 0u32 {
                    let m = checked_mul_num(res, base);
                    if !m.ok {
                        ok = false;
                    } else {
                        res = m.val;
                    }
                }
                exp >>= 1u32;
                if ok && exp > 0u32 {
                    let m = checked_mul_num(base, base);
                    if !m.ok {
                        ok = false;
                    } else {
                        base = m.val;
                    }
                }
            }
            val = res;
        }
        BinResult { ok, val }
    }
    fn gpu_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let one = Num::from_int(1);
        let minus_one = Num::from_int(-1);
        let uf = UNum::cast_from(fixed);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut n_targets = 0u32;
        let mut t0 = zero;
        let mut t1 = zero;
        if !is_backward {
            let mut is_minus_one = false;
            if comptime!(IS_SIGNED) {
                is_minus_one = fixed == minus_one;
            }
            if fixed == zero {
                if goal0 == one {
                    t0 = zero;
                    n_targets = 1u32;
                } else if goal0 == zero {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            } else if fixed == one {
                if goal0 == one {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            } else if is_minus_one {
                if goal0 == one || goal0 == minus_one {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
            } else if goal0 == one {
                t0 = zero;
                n_targets = 1u32;
            } else {
                let mut pwr = one;
                let mut e = 1u32;
                let mut keep_going = true;
                while keep_going && e < comptime!(NUM_BITS) {
                    let m = checked_mul_num(pwr, fixed);
                    if !m.ok {
                        keep_going = false;
                    } else {
                        pwr = m.val;
                        if pwr == goal0 {
                            t0 = Num::cast_from(e);
                            n_targets = 1u32;
                            keep_going = false;
                        }
                    }
                    e += 1u32;
                }
            }
        } else {
            let mut neg_f = false;
            if comptime!(IS_SIGNED) {
                neg_f = fixed < zero;
            }
            if !neg_f {
                if fixed == zero {
                    if goal0 == one {
                        cls = comptime!(CLS_BUCKET_SCAN);
                    }
                } else if fixed == one {
                    t0 = goal0;
                    n_targets = 1u32;
                } else if u64::cast_from(uf) >= comptime!(NUM_BITS as u64) {
                    if goal0 == zero {
                        t0 = zero;
                        n_targets = 1u32;
                    } else if goal0 == one {
                        t0 = one;
                        n_targets = 1u32;
                        if comptime!(IS_SIGNED) {
                            if (uf & UNum::from_int(1)) == UNum::from_int(0) {
                                t1 = minus_one;
                                n_targets = 2u32;
                            }
                        }
                    } else if comptime!(IS_SIGNED) {
                        if goal0 == minus_one && (uf & UNum::from_int(1)) == UNum::from_int(1) {
                            t0 = minus_one;
                            n_targets = 1u32;
                        }
                    }
                } else {
                    cls = comptime!(CLS_BUCKET_SCAN);
                }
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
