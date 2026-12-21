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

/// Matcher strategy and pruning configuration.
pub struct MatcherConfig;

impl MatcherConfig {
    /// `true` when `match_one(i, o)` accepts only `o == GOAL[i]`, enabling out0
    /// hashing and binary-only leaf pruning; `false` for custom output matching.
    pub const EXACT_GOAL: bool = true;

    /// `true` checks leaf outputs one by one for early rejection; `false`
    /// materializes outputs and calls `match_all` directly.
    pub const MATCH_1BY1: bool = true;

    /// `output[0]` bucket cap (`Some(1024)` default; minimum `32`). Lower toward
    /// `32` for faster bucket scans; raise to reduce bucket metadata. `None`
    /// disables bucketing and out0 hashing when `EXACT_GOAL` is set.
    pub const MAX_BUCKET_SIZE: Option<usize> = Some(1024);

    /// Apply `output_has_conflict` pruning at lengths `<=` this (defaults to
    /// `MAX_LENGTH - 4` on GPU and `MAX_LENGTH - 2` on CPU). Raise to prune more
    /// lengths or lower if the pairwise conflict check costs more than it prunes.
    pub const MAX_CONFLICT_LENGTH: usize = if cfg!(feature = "gpu") {
        MAX_LENGTH.saturating_sub(4)
    } else {
        MAX_LENGTH.saturating_sub(2)
    };
}

/// CPU matcher; methods can read `GOAL` and `INPUTS` from `src/params.rs`.
pub struct Matcher {}

impl Match for Matcher {
    fn new() -> Self {
        Self {}
    }

    // Override the default match_one, other methods in the Match trait can be
    // overridden as well.
    fn match_one(&mut self, index: usize, output: Num) -> bool {
        output == GOAL[index]
    }
}

/// GPU matcher. Methods receive `goal` and 2D row-major `inputs`; `match_all`
/// creates a fresh matcher, checks all outputs, and calls `match_final`.
#[cfg(feature = "gpu")]
#[derive(CubeType)]
pub struct GpuMatcher {}

#[cfg(feature = "gpu")]
#[cube]
impl GpuMatcher {
    pub fn new() -> GpuMatcher {
        GpuMatcher {}
    }

    pub fn match_one(
        &mut self,
        index: usize,
        output: Num,
        goal: &[Num],
        _inputs: &Tensor<Num>,
    ) -> bool {
        output == goal[index]
    }

    pub fn match_all(
        output: &mut Array<Num>,
        goal: &[Num],
        inputs: &Tensor<Num>,
        has_left: bool,
        op_idx: u8,
        el_meta: u32,
        er_meta: u32,
        el_vc: u64,
        er_vc: u64,
    ) -> bool {
        let mut matcher = GpuMatcher::new();
        let mut ok = true;
        if comptime!(crate::gpu::UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 0usize..comptime!(GOAL.len()) {
                if ok && !matcher.match_one(d, output[d], goal, inputs) {
                    ok = false;
                }
            }
        } else {
            let mut d = 0usize;
            while ok && d < comptime!(GOAL.len()) {
                if !matcher.match_one(d, output[d], goal, inputs) {
                    ok = false;
                }
                d += 1usize;
            }
        }
        if ok {
            ok = matcher.match_final(
                has_left, op_idx, el_meta, er_meta, el_vc, er_vc, goal, inputs,
            );
        }
        ok
    }

    pub fn output_has_conflict(&mut self, output: &mut Array<Num>, goal: &[Num]) -> bool {
        // Conflict when two dims have equal output but different goals.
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
        _inputs: &Tensor<Num>,
    ) -> bool {
        true
    }
}

/// Target output vector.
pub const GOAL: &[Num] = &[1, 2, 3, 4, 5, 6, 7, 8];

pub const MAX_LENGTH: usize = 14;
/// Lengths `1..=MAX_CACHE_LENGTH` are cached; must satisfy
/// `1 <= MAX_CACHE_LENGTH < MAX_LENGTH`. Defaults to `MAX_LENGTH - 7`
/// (recommended for GPU); `MAX_LENGTH - 5` is recommended for CPU.
pub const MAX_CACHE_LENGTH: usize = 7;
/// Deduplicate GPU frontier levels `<=` this at flush entry (default
/// `MAX_LENGTH - 4`). Raise to dedupe more levels or lower to save dedupe time.
#[cfg_attr(not(feature = "gpu"), allow(dead_code))]
pub const FRONTIER_DEDUPE_MAX_LVL: usize = MAX_LENGTH.saturating_sub(4);
/// Prune against the cached-output hash at target lengths `<=` this. Defaults
/// to `MAX_LENGTH - 2` on CPU and `MAX_LENGTH - 3` with GPU compiled; raise to
/// prune more levels or lower if hash lookups cost more than they save.
pub const GLOBAL_HASH_DEDUPE_MAX_LVL: usize = if cfg!(feature = "gpu") {
    MAX_LENGTH.saturating_sub(3)
} else {
    MAX_LENGTH.saturating_sub(2)
};
/// Lowest GPU level handled by the fused tail. Default `MAX_LENGTH - 1` skips
/// fusion; use `MAX_LENGTH - 2` to fuse the last frame or `MAX_LENGTH - 3` for
/// both final frames (with a lower `FRONTIER_DEDUPE_MAX_LVL`).
#[cfg_attr(not(feature = "gpu"), allow(dead_code))]
pub const MIN_FUSED_LVL: usize = MAX_LENGTH.saturating_sub(1);
/// CPU lengths `>=` this use Rayon (default `MAX_CACHE_LENGTH + 1`). Lower to
/// parallelize earlier, raise if thread overhead dominates small levels, or set
/// above `MAX_LENGTH` to stay single-threaded.
pub const MIN_MULTITHREAD_LENGTH: usize = MAX_CACHE_LENGTH + 1;
pub const LITERALS: &[Num] = &[];
/// Include all numbers in `1..=MAX_LITERAL` in addition to `LITERALS`. Larger
/// ranges provide bigger constants at the cost of more literal candidates.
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
/// `None` disables error modeling.
pub const ERROR_VALUE: Option<Num> = None;

/// Apply invertible operators on GOAL and cached expressions to find
/// expressions up to 2*MAX_CACHE_LENGTH+1 length.
/// Does not support custom Matcher; `false` disables this search.
pub const ENABLE_INVERSE_SEARCH: bool = false;
