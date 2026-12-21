#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::ops::{GOAL_LEN, GPU_BUCKETING};
use crate::gpu::UNROLL_GOAL_ARRAYS;
use crate::params::{GpuMatcher, MatcherConfig, Num};

#[cube]
pub(super) fn gpu_dim0_matches(val0: Num, goal: &[Num], inputs: &Tensor<Num>) -> bool {
    let mut ok = true;
    if comptime!(MatcherConfig::EXACT_GOAL || GPU_BUCKETING) {
        let mut m = GpuMatcher::new();
        ok = m.match_one(0usize, val0, goal, inputs);
    }
    ok
}

#[cube]
pub(super) fn gpu_match_vec(
    out_buf: &mut Array<Num>,
    goal: &[Num],
    inputs: &Tensor<Num>,
    has_left: bool,
    op_idx: u8,
    el_meta: u32,
    er_meta: u32,
    el_vc: u64,
    er_vc: u64,
) -> bool {
    if comptime!(MatcherConfig::MATCH_1BY1) {
        let mut m = GpuMatcher::new();
        let mut ok = true;
        if comptime!(UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 0usize..comptime!(GOAL_LEN) {
                if ok && !m.match_one(d, out_buf[d], goal, inputs) {
                    ok = false;
                }
            }
        } else {
            let mut d = 0usize;
            while ok && d < comptime!(GOAL_LEN) {
                if !m.match_one(d, out_buf[d], goal, inputs) {
                    ok = false;
                }
                d += 1usize;
            }
        }
        if ok {
            ok = m.match_final(
                has_left, op_idx, el_meta, er_meta, el_vc, er_vc, goal, inputs,
            );
        }
        ok
    } else {
        GpuMatcher::match_all(
            out_buf, goal, inputs, has_left, op_idx, el_meta, er_meta, el_vc, er_vc,
        )
    }
}
