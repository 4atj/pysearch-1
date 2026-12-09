#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::{gpu_false, gpu_true, GpuBinaryOp};
use crate::gpu::ops::{BinResult, SolvedTargets, CLS_BUCKET_SCAN, CLS_TARGETS};
use crate::operator::*;
use crate::params::Num;

#[cube]
fn cmp_solve_out0(goal0: Num) -> SolvedTargets {
    let zero = Num::from_int(0);
    let one = Num::from_int(1);
    let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
    if goal0 == zero || goal0 == one {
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

#[cube]
impl GpuBinaryOp for OpLt {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: if l < r {
                Num::from_int(1)
            } else {
                Num::from_int(0)
            },
        }
    }
    fn gpu_solve_out0(_b: bool, _f: Num, goal0: Num) -> SolvedTargets {
        cmp_solve_out0(goal0)
    }
    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool {
        let one = Num::from_int(1);
        if !is_backward {
            if goal0 == one {
                b_max <= fixed
            } else {
                b_min > fixed
            }
        } else if goal0 == one {
            b_min >= fixed
        } else {
            b_max < fixed
        }
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpLe {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: if l <= r {
                Num::from_int(1)
            } else {
                Num::from_int(0)
            },
        }
    }
    fn gpu_solve_out0(_b: bool, _f: Num, goal0: Num) -> SolvedTargets {
        cmp_solve_out0(goal0)
    }
    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool {
        let one = Num::from_int(1);
        if !is_backward {
            if goal0 == one {
                b_max < fixed
            } else {
                b_min >= fixed
            }
        } else if goal0 == one {
            b_min > fixed
        } else {
            b_max <= fixed
        }
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpGt {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: if l > r {
                Num::from_int(1)
            } else {
                Num::from_int(0)
            },
        }
    }
    fn gpu_solve_out0(_b: bool, _f: Num, goal0: Num) -> SolvedTargets {
        cmp_solve_out0(goal0)
    }
    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool {
        let one = Num::from_int(1);
        if !is_backward {
            if goal0 == one {
                b_min >= fixed
            } else {
                b_max < fixed
            }
        } else if goal0 == one {
            b_max <= fixed
        } else {
            b_min > fixed
        }
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpGe {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: if l >= r {
                Num::from_int(1)
            } else {
                Num::from_int(0)
            },
        }
    }
    fn gpu_solve_out0(_b: bool, _f: Num, goal0: Num) -> SolvedTargets {
        cmp_solve_out0(goal0)
    }
    fn gpu_outer_dim_ok(_b: bool, _xo: Num, _g: Num) -> bool {
        gpu_true()
    }
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool {
        let one = Num::from_int(1);
        if !is_backward {
            if goal0 == one {
                b_min > fixed
            } else {
                b_max <= fixed
            }
        } else if goal0 == one {
            b_max < fixed
        } else {
            b_min >= fixed
        }
    }
    fn gpu_tile_early_break(_b: bool, _o: Num, _g: Num, _b0: Num) -> bool {
        gpu_false()
    }
    fn gpu_shift_matches(_f: Num, _sh: u32, _g: Num) -> bool {
        gpu_false()
    }
}

#[cube]
impl GpuBinaryOp for OpEq {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: if l == r {
                Num::from_int(1)
            } else {
                Num::from_int(0)
            },
        }
    }
    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut n_targets = 0u32;
        if goal0 == Num::from_int(1) {
            n_targets = 1u32;
        } else if goal0 == zero {
            cls = comptime!(CLS_BUCKET_SCAN);
        }
        SolvedTargets {
            cls,
            is_shift_inline: false,
            n_targets,
            t0: fixed,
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
impl GpuBinaryOp for OpNe {
    fn gpu_can_apply(_l: u32, _r: u32) -> bool {
        gpu_true()
    }
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult {
        BinResult {
            ok: true,
            val: if l != r {
                Num::from_int(1)
            } else {
                Num::from_int(0)
            },
        }
    }
    fn gpu_solve_out0(_b: bool, fixed: Num, goal0: Num) -> SolvedTargets {
        let zero = Num::from_int(0);
        let mut cls = u32::cast_from(comptime!(CLS_TARGETS));
        let mut n_targets = 0u32;
        if goal0 == zero {
            n_targets = 1u32;
        } else if goal0 == Num::from_int(1) {
            cls = comptime!(CLS_BUCKET_SCAN);
        }
        SolvedTargets {
            cls,
            is_shift_inline: false,
            n_targets,
            t0: fixed,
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
