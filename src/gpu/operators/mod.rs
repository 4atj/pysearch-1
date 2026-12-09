#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::ops::{BinResult, SolvedTargets};
use crate::params::Num;

#[cube]
pub trait GpuUnaryOp: 'static + Send + Sync {
    fn gpu_apply_raw(x: Num) -> Num;
}

#[cube]
pub trait GpuBinaryOp: 'static + Send + Sync {
    fn gpu_can_apply(el_meta: u32, er_meta: u32) -> bool;
    fn gpu_apply_raw(l: Num, r: Num) -> BinResult;
    fn gpu_solve_out0(is_backward: bool, fixed: Num, goal0: Num) -> SolvedTargets;
    fn gpu_outer_dim_ok(is_backward: bool, xo: Num, g: Num) -> bool;
    fn gpu_tile_can_skip(
        is_backward: bool,
        fixed: Num,
        goal0: Num,
        b_min: Num,
        b_max: Num,
    ) -> bool;
    fn gpu_tile_early_break(
        is_backward: bool,
        outer_out0: Num,
        goal0: Num,
        b0: Num,
    ) -> bool;
    fn gpu_shift_matches(fixed: Num, shift: u32, goal0: Num) -> bool;
}

#[cube]
pub(super) fn gpu_true() -> bool {
    let mut r = false;
    r = true;
    r
}

#[cube]
pub(super) fn gpu_false() -> bool {
    let mut r = false;
    r = false;
    r
}

mod arith;
mod bitwise;
mod cmp;
mod logical;
mod unary;
