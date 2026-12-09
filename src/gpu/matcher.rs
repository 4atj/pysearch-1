#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::ops::GOAL_LEN;
use crate::gpu::UNROLL_GOAL_ARRAYS;
use crate::matcher::Match as _;
use crate::params::{GpuMatcher, Matcher, Num};

#[cube]
pub(super) fn gpu_dim0_matches(val0: Num, goal0: Num) -> bool {
    let mut ok = true;
    if comptime!(Matcher::EXACT_GOAL || Matcher::MATCH_1BY1) {
        let mut m = GpuMatcher::new();
        ok = m.match_one(0usize, val0, goal0);
    }
    ok
}

#[cube]
pub(super) fn gpu_match_vec(out_buf: &mut Array<Num>, goal: &[Num]) -> bool {
    let mut m = GpuMatcher::new();
    let mut ok = true;
    if comptime!(Matcher::MATCH_1BY1) {
        if comptime!(UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 0usize..comptime!(GOAL_LEN) {
                if ok && !m.match_one(d, out_buf[d], goal[d]) {
                    ok = false;
                }
            }
        } else {
            let mut d = 0usize;
            while ok && d < comptime!(GOAL_LEN) {
                if !m.match_one(d, out_buf[d], goal[d]) {
                    ok = false;
                }
                d += 1usize;
            }
        }
    } else {
        ok = m.match_all(out_buf, goal);
    }
    ok
}
