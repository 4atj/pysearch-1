use crate::{matcher::Match, operator::*};

#[cfg(feature = "gpu")]
use cubecl::prelude::*;

pub type Num = i32;

pub struct Input {
    pub name: &'static str,
    pub vec: &'static [Num],
    pub min_uses: u8,
    pub max_uses: u8,
}

// Test input: map bytes of "pysearch" to 1,2,3,4,5,6,7,8. Should find 5*(79^n-n*n)%9 at length 14
pub const INPUTS: &[Input] = &[Input {
    name: "n",
    vec: &[
        b'p' as i32,
        b'y' as i32,
        b's' as i32,
        b'e' as i32,
        b'a' as i32,
        b'r' as i32,
        b'c' as i32,
        b'h' as i32,
    ],
    min_uses: 1,
    max_uses: 255,
}];

pub struct Matcher {}

impl Match for Matcher {
    // Set to `false` if `match_one(i, o)` can accept values != `GOAL[i]`.
    // const EXACT_GOAL: bool = false;
    // const MATCH_1BY1: bool = true;
    // const MAX_BUCKET_SIZE: Option<usize> = Some(1024);

    fn new() -> Self {
        Self {}
    }

    // Override the default match_one, other methods in the Match trait can be
    // overridden as well.
    fn match_one(&mut self, index: usize, output: Num) -> bool {
        output == GOAL[index]
    }
}

/// GPU counterpart to `Matcher`.
#[cfg(feature = "gpu")]
#[derive(CubeType)]
pub struct GpuMatcher {}

#[cfg(feature = "gpu")]
#[cube]
impl GpuMatcher {
    pub fn new() -> GpuMatcher {
        GpuMatcher {}
    }

    pub fn match_one(&mut self, index: usize, output: Num, goal: &[Num], _inputs: &[Num]) -> bool {
        output == goal[index]
    }

    pub fn match_all(&mut self, output: &mut Array<Num>, goal: &[Num], inputs: &[Num]) -> bool {
        let mut ok = true;
        if comptime!(crate::gpu::UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 0usize..comptime!(GOAL.len()) {
                if ok && !self.match_one(d, output[d], goal, inputs) {
                    ok = false;
                }
            }
        } else {
            let mut d = 0usize;
            while ok && d < comptime!(GOAL.len()) {
                if !self.match_one(d, output[d], goal, inputs) {
                    ok = false;
                }
                d += 1usize;
            }
        }
        ok
    }

    pub fn output_has_conflict(&mut self, output: &mut Array<Num>, goal: &[Num]) -> bool {
        // GPU port of the default `Match::output_has_conflict`: conflict when
        // two dims produce the same output value but have different goals.
        // Pairwise scan; early-exits on the first conflicting pair.
        let mut conflict = false;
        let mut i = 0usize;
        while i < comptime!(GOAL.len()) && !conflict {
            let oi = output[i];
            let gi = goal[i];
            let mut j = i + 1usize;
            while j < comptime!(GOAL.len()) && !conflict {
                if oi == output[j] && gi != goal[j] {
                    conflict = true;
                }
                j += 1usize;
            }
            i += 1usize;
        }
        conflict
    }

    pub fn match_final(
        &mut self,
        _has_left: bool,
        _op_idx: u8,
        _el_meta: u32,
        _er_meta: u32,
        _el_vc: u64,
        _er_vc: u64,
        _goal: &[Num],
        _inputs: &[Num],
    ) -> bool {
        true
    }
}

// Problem/search configuration shared by all matchers. Matcher-dependent
// strategy/pruning constants (`EXACT_GOAL`, `MATCH_1BY1`, `MAX_BUCKET_SIZE`,
// `MAX_CONFLICT_LENGTH`) live on the `Match` trait; constants here are `pub`
// so sibling modules can import them.
pub const GOAL: &[Num] = &[1, 2, 3, 4, 5, 6, 7, 8];

pub const MAX_LENGTH: usize = 14;
/// Recommended: `MAX_LENGTH - 5` for CPU, `MAX_LENGTH - 7` for GPU
pub const MAX_CACHE_LENGTH: usize = 9;
/// Highest frontier level deduplicated at flush entry (0 disables).
pub const FRONTIER_DEDUPE_MAX_LVL: usize = MAX_LENGTH.saturating_sub(3);
/// Highest target length pruned against the global cached-output hash (0 disables).
pub const GLOBAL_HASH_DEDUPE_MAX_LVL: usize = MAX_LENGTH.saturating_sub(3);
/// Lowest GPU level handled by the fused tail. The fused tail only covers
/// the last two levels (`MAX_LENGTH - 3` and `MAX_LENGTH - 2`); values above
/// `MAX_LENGTH - 2` disable it. Disabled by default below `MAX_LENGTH = 4`.
pub const MIN_FUSED_LVL: usize = if MAX_LENGTH >= 4 {
    MAX_LENGTH - 2
} else {
    MAX_LENGTH
};
pub const MIN_MULTITHREAD_LENGTH: usize = MAX_CACHE_LENGTH + 1;
pub const LITERALS: &[Num] = &[];
/// If not 0, include all numbers in 1..=MAX_LITERAL in addition to LITERALS.
pub const MAX_LITERAL: Num = 99;

crate::define_binary_operators! {
    OpOr,
    OpSpaceOr,
    OpOrSpace,
    // OpSpaceOrSpace,
    // OpOrSymbol,
    // OpOrLogical,
    // OpAnd,
    // OpSpaceAnd,
    // OpAndSpace,
    // OpSpaceAndSpace,
    // OpAndSymbol,
    // OpAndLogical,
    OpLt,
    OpLe,
    // OpGt,
    // OpGe,
    // OpEq,
    // OpNe,
    OpBitOr,
    OpBitXor,
    OpBitAnd,
    OpBitShl,
    OpBitShr,
    // OpBitShlWrap,
    // OpBitShrWrap,
    OpAdd,
    OpSub,
    OpMul,
    OpModFloor,
    OpDivFloor,
    // OpModTrunc,
    // OpDivTrunc,
    // OpGcd,
    OpExp,
}

crate::define_unary_operators! {
    OpBitNeg,
    OpNeg,
    // OpNot,
}

/// If set, e.g. to `Some(-159236)`, this arbitrary number is chosen to represent errors.
/// That is, pysearch will pretend 1/0 = -159236, and -159236 * 2 = -159236, and so on.
pub const ERROR_VALUE: Option<Num> = None;

/// Apply invertible operators on GOAL and cached expressions to find
/// expressions up to 2*MAX_CACHE_LENGTH+1 length.
/// Does not support custom Matcher.
pub const ENABLE_INVERSE_SEARCH: bool = false;
