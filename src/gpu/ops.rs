#![allow(dead_code, unused_assignments)]

use cubecl::prelude::*;

use crate::{
    matcher::Match as _,
    operator::{
        hash_u64, UnaryOp, HASH_GAMMA, HASH_MIX1, HASH_MIX2, HASH_VEC_ADD, MIN_BINARY_OP_LEN,
    },
    params::{
        Matcher, Num, BINARY_OPERATORS, ERROR_VALUE, GOAL, INPUTS, MAX_LENGTH, UNARY_OPERATORS,
    },
};

pub trait NumKind {
    type UNum: Int + TrailingZeros + CountOnes + CubeElement;
}
impl NumKind for i16 {
    type UNum = u16;
}
impl NumKind for u16 {
    type UNum = u16;
}
impl NumKind for i32 {
    type UNum = u32;
}
impl NumKind for u32 {
    type UNum = u32;
}
impl NumKind for i64 {
    type UNum = u64;
}
impl NumKind for u64 {
    type UNum = u64;
}

pub type UNum = <Num as NumKind>::UNum;

// -----------------------------------------------------------------------------
// Compile-Time Problem Constants & GPU Limits
// -----------------------------------------------------------------------------

pub const GOAL_LEN: usize = GOAL.len();
pub const UNROLL_GOAL_DIMS: bool = false;
pub const UNROLL_GOAL_ARRAYS: bool = false;
pub const NUM_INPUTS: usize = INPUTS.len();
pub const NUM_BITS: u32 = Num::BITS;
#[allow(unused_comparisons)]
pub const IS_SIGNED: bool = Num::MIN < 0;
pub const HAS_ERR: bool = ERROR_VALUE.is_some();
pub const ERR_VAL: Num = match ERROR_VALUE {
    Some(v) => v,
    None => 0,
};

pub const BLOCK_SIZE: usize = 64;
const _: () = assert!(BLOCK_SIZE >= 32 && BLOCK_SIZE <= 1024 && BLOCK_SIZE.is_power_of_two());
pub const GPU_BUCKETING: bool = Matcher::MAX_BUCKET_SIZE.is_some();
pub const MAX_SCAN_BKT_LEN: usize = match Matcher::MAX_BUCKET_SIZE {
    Some(n) => n,
    None => 0,
};
pub const MAX_GPU_BIN_OPS: usize = u64::BITS as usize;
pub const MAX_GPU_UNARY_OPS: usize = u64::BITS as usize;
pub const MAX_GPU_STEPS: usize = 32;
pub const MAX_GPU_LEVELS: usize = 32;
pub const MAX_GPU_MATCHES: usize = 65_536;

// Runtime kernel flags bitmask (`flags: u32`)
pub const FLAG_IS_ROOT: u32 = 1 << 0;
pub const FLAG_SWAP_OI: u32 = 1 << 1;
pub const FLAG_DO_UNARY_LEAF2: u32 = 1 << 2;
pub const FLAG_TWO_STEP: u32 = 1 << 2;
pub const FLAG_PRUNE_BY_HASH: u32 = 1 << 3;
pub const FLAG_GOAL_IS_BINARY: u32 = 1 << 4;

#[inline(always)]
pub const fn pack_kernel_flags(
    is_root: bool,
    swap_oi: bool,
    unary2_or_two_step: bool,
    prune_by_hash: bool,
    goal_is_binary: bool,
) -> u32 {
    (is_root as u32)
        | ((swap_oi as u32) << 1)
        | ((unary2_or_two_step as u32) << 2)
        | ((prune_by_hash as u32) << 3)
        | ((goal_is_binary as u32) << 4)
}

// Match & trace buffer layout
pub const MATCH_HEADER_WORDS: usize = 4;
pub const MATCH_STEP_WORDS: usize = 2;
pub const MATCH_STRIDE: usize = MATCH_HEADER_WORDS + MATCH_STEP_WORDS * MAX_GPU_STEPS;
pub const TRACE_WORDS: usize = 3;

// Trace / match step kinds
pub const KIND_ROOT_BIN: u8 = 0;
pub const KIND_ROOT_UNARY: u8 = 1;
pub const KIND_ROOT_PARENS: u8 = 2;
pub const KIND_STEP_BIN_R: u8 = 3; // left = frontier, right = cached
pub const KIND_STEP_BIN_L: u8 = 4; // left = cached, right = frontier
pub const KIND_STEP_UNARY: u8 = 5;
pub const KIND_STEP_PARENS: u8 = 6;

// Solver classes (`SolvedTargets.cls`)
pub const CLS_TARGETS: u32 = 0;
pub const CLS_BUCKET_SCAN: u32 = 1;

// Packed metadata bit layout (`u32`)
pub const META_OP_SHIFT: u32 = 8;
pub const META_LIT_BIT: u32 = 16;
pub const META_OK_BEF_BIT: u32 = 17;
pub const META_OK_AFT_BIT: u32 = 18;
pub const META_LEN_SHIFT: u32 = 19;
pub const FRONTIER_ID_BIT: u32 = 0x8000_0000;

// Hash table / Bloom filter layout
pub const OUT0_HASH_EMPTY: u32 = u32::MAX;
pub const GLOBAL_HASH_EMPTY: u64 = u64::MAX;
pub const HASH_SLOT_WORDS: usize = 2;
pub const HASH_GAMMA_2: u64 = 0x517c_c1b7_2722_0a95;
pub const HASH_VEC_ADD_2: u64 = 0x2545_f491_4f6c_dd1d;
pub const HASH_HI_MASK: u64 = !0xFFu64;
pub const HASH_PREC_MASK: u64 = 0xFFu64;
pub const BLOOM_MIN_WORDS: usize = 16_384;
pub const BLOOM_MAX_WORDS: usize = 2_097_152; // 8 MiB
pub const BLOOM_SHIFT_1: u64 = 54;
pub const BLOOM_SHIFT_2: u64 = 59;
pub const BLOOM_BIT_MASK: u32 = 31;

pub const MIN_USES_PACKED: u64 = pack_input_uses(true);
pub const MAX_USES_PACKED: u64 = pack_input_uses(false);

const fn pack_input_uses(is_min: bool) -> u64 {
    let mut p = 0u64;
    let mut i = 0;
    while i < INPUTS.len() {
        let v = if is_min {
            INPUTS[i].min_uses
        } else {
            INPUTS[i].max_uses
        };
        p |= (v as u64) << (i * 8);
        i += 1;
    }
    p
}

// -----------------------------------------------------------------------------
// Host Packing & Hashing Helpers
// -----------------------------------------------------------------------------

#[inline(always)]
pub fn num_to_u64(v: Num) -> u64 {
    match std::mem::size_of::<Num>() {
        2 => (v as u16) as u64,
        4 => (v as u32) as u64,
        8 => v as u64,
        _ => unreachable!(),
    }
}

#[inline(always)]
pub fn gpu_hash_u64_host(x: u64) -> u64 {
    hash_u64(x)
}

#[inline(always)]
pub fn gpu_hash_vec128_host(vals: &[Num]) -> (u64, u64) {
    let mut h1 = HASH_GAMMA;
    let mut h2 = HASH_GAMMA_2;
    for &v in vals {
        let z = hash_u64(num_to_u64(v));
        h1 ^= z;
        h1 = h1
            .rotate_left(27)
            .wrapping_mul(HASH_MIX2)
            .wrapping_add(HASH_VEC_ADD);
        h2 ^= z;
        h2 = h2
            .rotate_left(31)
            .wrapping_mul(HASH_MIX1)
            .wrapping_add(HASH_VEC_ADD_2);
    }
    let lo = hash_u64(h1);
    let hi = hash_u64(h2 ^ lo);
    (lo, hi)
}

#[inline(always)]
pub fn pack_meta_host(
    prec: u8,
    op_idx: u8,
    is_lit: bool,
    ok_before: bool,
    ok_after: bool,
    len: usize,
) -> u32 {
    (prec as u32)
        | ((op_idx as u32) << META_OP_SHIFT)
        | ((is_lit as u32) << META_LIT_BIT)
        | ((ok_before as u32) << META_OK_BEF_BIT)
        | ((ok_after as u32) << META_OK_AFT_BIT)
        | ((len as u32) << META_LEN_SHIFT)
}

#[inline(always)]
pub fn pack_var_counts_host(vc: &[u8]) -> u64 {
    let mut packed = 0u64;
    for (i, &c) in vc.iter().enumerate() {
        packed |= (c as u64) << (i * 8);
    }
    packed
}

#[inline(always)]
pub fn pack_bkt_range_host(start: usize, len: u64) -> u64 {
    (start as u64) | (len << 32)
}

#[inline(always)]
pub fn pack_global_hash_hi_host(h_hi: u64, prec: u8) -> u64 {
    (h_hi & HASH_HI_MASK) | (prec as u64)
}

pub fn bin_is_leaf_at(idx: usize, is_max: bool, is_preleaf: bool) -> bool {
    is_max
        || (is_preleaf
            && (UNARY_OPERATORS.is_empty() || BINARY_OPERATORS[idx].prec < UnaryOp::PREC))
}

// -----------------------------------------------------------------------------
// CubeCL Device Helpers
// -----------------------------------------------------------------------------

#[derive(CubeType, Clone, Copy)]
pub struct BinResult {
    pub ok: bool,
    pub val: Num,
}

#[derive(CubeType, Clone, Copy)]
pub struct VcResult {
    pub ok: bool,
    pub vc: u64,
}

#[derive(CubeType, Clone, Copy)]
pub struct SolvedTargets {
    pub cls: u32,
    pub is_shift_inline: bool,
    pub n_targets: u32,
    pub t0: Num,
    pub t1: Num,
    pub t2: Num,
    pub t3: Num,
}

#[cube]
pub fn solved_none() -> SolvedTargets {
    let zero = Num::from_int(0);
    SolvedTargets {
        cls: comptime!(CLS_TARGETS),
        is_shift_inline: false,
        n_targets: 0u32,
        t0: zero,
        t1: zero,
        t2: zero,
        t3: zero,
    }
}

#[cube]
pub fn solved_bucket_scan() -> SolvedTargets {
    let zero = Num::from_int(0);
    SolvedTargets {
        cls: comptime!(CLS_BUCKET_SCAN),
        is_shift_inline: false,
        n_targets: 0u32,
        t0: zero,
        t1: zero,
        t2: zero,
        t3: zero,
    }
}

#[cube]
pub fn solved_one(t0: Num) -> SolvedTargets {
    let zero = Num::from_int(0);
    SolvedTargets {
        cls: comptime!(CLS_TARGETS),
        is_shift_inline: false,
        n_targets: 1u32,
        t0,
        t1: zero,
        t2: zero,
        t3: zero,
    }
}

#[cube]
pub fn solved_two(t0: Num, t1: Num) -> SolvedTargets {
    let zero = Num::from_int(0);
    SolvedTargets {
        cls: comptime!(CLS_TARGETS),
        is_shift_inline: false,
        n_targets: 2u32,
        t0,
        t1,
        t2: zero,
        t3: zero,
    }
}

#[cube]
pub fn solved_shift_inline() -> SolvedTargets {
    let zero = Num::from_int(0);
    SolvedTargets {
        cls: comptime!(CLS_TARGETS),
        is_shift_inline: true,
        n_targets: 0u32,
        t0: zero,
        t1: zero,
        t2: zero,
        t3: zero,
    }
}

#[cube]
pub fn bkt_range_start(r64: u64) -> u32 {
    u32::cast_from(r64)
}

#[cube]
pub fn bkt_range_len(r64: u64) -> u32 {
    u32::cast_from(r64 >> 32u64)
}

#[cube]
pub fn gpu_hash_u64(mut x: u64) -> u64 {
    x += comptime!(HASH_GAMMA);
    x = (x ^ (x >> 30u64)) * comptime!(HASH_MIX1);
    x = (x ^ (x >> 27u64)) * comptime!(HASH_MIX2);
    x ^ (x >> 31u64)
}

#[cube]
pub fn gpu_hash_vec128(v: &mut Array<Num>) -> Hash128 {
    let mut h1 = u64::cast_from(comptime!(HASH_GAMMA));
    let mut h2 = u64::cast_from(comptime!(HASH_GAMMA_2));
    if comptime!(UNROLL_GOAL_ARRAYS) {
        #[unroll]
        for d in 0usize..comptime!(GOAL_LEN) {
            let z = gpu_hash_u64(u64::cast_from(UNum::cast_from(v[d])));
            h1 ^= z;
            h1 = ((h1 << 27u64) | (h1 >> 37u64)) * comptime!(HASH_MIX2) + comptime!(HASH_VEC_ADD);
            h2 ^= z;
            h2 = ((h2 << 31u64) | (h2 >> 33u64)) * comptime!(HASH_MIX1) + comptime!(HASH_VEC_ADD_2);
        }
    } else {
        for d in 0usize..comptime!(GOAL_LEN) {
            let z = gpu_hash_u64(u64::cast_from(UNum::cast_from(v[d])));
            h1 ^= z;
            h1 = ((h1 << 27u64) | (h1 >> 37u64)) * comptime!(HASH_MIX2) + comptime!(HASH_VEC_ADD);
            h2 ^= z;
            h2 = ((h2 << 31u64) | (h2 >> 33u64)) * comptime!(HASH_MIX1) + comptime!(HASH_VEC_ADD_2);
        }
    }
    let lo = gpu_hash_u64(h1);
    let hi = gpu_hash_u64(h2 ^ lo);
    Hash128 { lo, hi }
}

#[derive(CubeType, Clone, Copy)]
pub struct Hash128 {
    pub lo: u64,
    pub hi: u64,
}

#[cube]
pub fn pack_meta(
    prec: u8,
    op_idx: u8,
    is_lit: bool,
    ok_before: bool,
    ok_after: bool,
    len: u8,
) -> u32 {
    let mut m = u32::cast_from(prec) | (u32::cast_from(op_idx) << comptime!(META_OP_SHIFT));
    if is_lit {
        m |= 1u32 << comptime!(META_LIT_BIT);
    }
    if ok_before {
        m |= 1u32 << comptime!(META_OK_BEF_BIT);
    }
    if ok_after {
        m |= 1u32 << comptime!(META_OK_AFT_BIT);
    }
    m | (u32::cast_from(len) << comptime!(META_LEN_SHIFT))
}

#[cube]
pub fn meta_prec(m: u32) -> u8 {
    u8::cast_from(m & 0xFFu32)
}
#[cube]
pub fn meta_op_idx(m: u32) -> u8 {
    u8::cast_from((m >> comptime!(META_OP_SHIFT)) & 0xFFu32)
}
#[cube]
pub fn meta_is_literal(m: u32) -> bool {
    ((m >> comptime!(META_LIT_BIT)) & 1u32) != 0u32
}
#[cube]
pub fn meta_ok_before_kw(m: u32) -> bool {
    ((m >> comptime!(META_OK_BEF_BIT)) & 1u32) != 0u32
}
#[cube]
pub fn meta_ok_after_kw(m: u32) -> bool {
    ((m >> comptime!(META_OK_AFT_BIT)) & 1u32) != 0u32
}

#[cube]
pub fn gpu_can_use_required_vars(vc: u64, length: u32) -> bool {
    let mut missing = 0u32;
    #[unroll]
    for i in 0usize..comptime!(NUM_INPUTS) {
        let shift = u64::cast_from(i) * 8u64;
        let c = u32::cast_from((vc >> shift) & 0xFFu64);
        let m = u32::cast_from((comptime!(MIN_USES_PACKED) >> shift) & 0xFFu64);
        if m > c {
            missing += m - c;
        }
    }
    length + missing * comptime!(1u32 + MIN_BINARY_OP_LEN as u32) <= comptime!(MAX_LENGTH as u32)
}

#[cube]
pub fn gpu_add_var_counts(vc1: u64, vc2: u64, length: u32) -> VcResult {
    let sum = vc1 + vc2;
    let mut ok = true;
    #[unroll]
    for i in 0usize..comptime!(NUM_INPUTS) {
        let shift = u64::cast_from(i) * 8u64;
        let c = u32::cast_from((sum >> shift) & 0xFFu64);
        let mx = u32::cast_from((comptime!(MAX_USES_PACKED) >> shift) & 0xFFu64);
        if c > mx {
            ok = false;
        }
    }
    if ok {
        ok = gpu_can_use_required_vars(sum, length);
    }
    VcResult { ok, vc: sum }
}

#[cube]
pub fn gpu_uses_required_vars(vc: u64) -> bool {
    let mut ok = true;
    #[unroll]
    for i in 0usize..comptime!(NUM_INPUTS) {
        let shift = u64::cast_from(i) * 8u64;
        let c = u32::cast_from((vc >> shift) & 0xFFu64);
        let m = u32::cast_from((comptime!(MIN_USES_PACKED) >> shift) & 0xFFu64);
        if c < m {
            ok = false;
        }
    }
    ok
}

#[cube]
pub fn outer_prec_can_pass(
    #[comptime] prec: u8,
    #[comptime] commutative: bool,
    #[comptime] right_assoc: bool,
    is_root: bool,
    is_backward: bool,
    outer_prec: u8,
    outer_level: u32,
    inner_level: u32,
) -> bool {
    let mut ok = false;
    if comptime!(commutative) {
        if comptime!(!right_assoc) {
            if !is_backward {
                if outer_prec >= prec {
                    let mut el_gt_er = true;
                    if is_root {
                        el_gt_er = outer_level > inner_level;
                    }
                    ok = !(el_gt_er && outer_prec > prec);
                }
            } else {
                ok = outer_prec > prec;
            }
        } else if !is_backward {
            ok = outer_prec > prec;
        } else if outer_prec >= prec {
            let mut el_gt_er = false;
            if is_root {
                el_gt_er = inner_level > outer_level;
            }
            ok = !(el_gt_er && outer_prec > prec);
        }
    } else if !is_backward {
        let req = comptime!(if right_assoc { prec + 1 } else { prec });
        ok = outer_prec >= req;
    } else {
        let req = comptime!(if right_assoc { prec } else { prec + 1 });
        ok = outer_prec >= req;
    }
    ok
}

#[cube]
pub fn arith_shr(l: Num, shift: u32) -> Num {
    let sh = UNum::cast_from(shift);
    let ul = UNum::cast_from(l);
    let mut out = Num::cast_from(ul >> sh);
    if comptime!(IS_SIGNED) {
        if l < Num::from_int(0) {
            out = Num::cast_from(!((!ul) >> sh));
        }
    }
    out
}

#[cube]
pub fn checked_mul_num(a: Num, b: Num) -> BinResult {
    let zero = Num::from_int(0);
    let mut ok = true;
    let mut val = zero;
    if comptime!(NUM_BITS == 16 && IS_SIGNED) {
        let p = i32::cast_from(a) * i32::cast_from(b);
        ok = p >= comptime!(i16::MIN as i32) && p <= comptime!(i16::MAX as i32);
        val = Num::cast_from(p);
    } else if comptime!(NUM_BITS == 16) {
        let p = u32::cast_from(a) * u32::cast_from(b);
        ok = p <= comptime!(u16::MAX as u32);
        val = Num::cast_from(p);
    } else if comptime!(NUM_BITS == 32 && IS_SIGNED) {
        let p = i64::cast_from(a) * i64::cast_from(b);
        ok = p >= comptime!(i32::MIN as i64) && p <= comptime!(i32::MAX as i64);
        val = Num::cast_from(p);
    } else if comptime!(NUM_BITS == 32) {
        let p = u64::cast_from(a) * u64::cast_from(b);
        ok = p <= comptime!(u32::MAX as u64);
        val = Num::cast_from(p);
    } else if comptime!(!IS_SIGNED) {
        let ua = u64::cast_from(UNum::cast_from(a));
        let ub = u64::cast_from(UNum::cast_from(b));
        ok = a == zero || u64::mul_hi(ua, ub) == 0u64;
        val = Num::cast_from(UNum::cast_from(ua * ub));
    } else if a != zero && b != zero {
        let neg = (a < zero && b > zero) || (a > zero && b < zero);
        let ua = if a < zero {
            0u64 - u64::cast_from(UNum::cast_from(a))
        } else {
            u64::cast_from(UNum::cast_from(a))
        };
        let ub = if b < zero {
            0u64 - u64::cast_from(UNum::cast_from(b))
        } else {
            u64::cast_from(UNum::cast_from(b))
        };
        if u64::mul_hi(ua, ub) != 0u64 {
            ok = false;
        } else {
            let p = ua * ub;
            let max_pos = comptime!(i64::MAX as u64);
            let limit = if neg { max_pos + 1u64 } else { max_pos };
            ok = p <= limit;
            val = if neg {
                Num::cast_from(UNum::cast_from(0u64 - p))
            } else {
                Num::cast_from(UNum::cast_from(p))
            };
        }
    }
    BinResult { ok, val }
}

#[cube]
pub fn mod_inv_pow2(odd: UNum) -> UNum {
    let mut inv = odd;
    let two = UNum::from_int(2);
    let iters = comptime!(if NUM_BITS == 16 {
        4
    } else if NUM_BITS == 32 {
        5
    } else {
        6
    });
    #[unroll]
    for _i in 0..iters {
        inv = inv * (two - odd * inv);
    }
    inv
}
