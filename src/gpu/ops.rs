#![allow(unused_assignments)]

use cubecl::prelude::*;

use crate::{
    matcher::Match as _,
    operator::{UnaryOp, HASH_GAMMA, MIN_BINARY_OP_LEN},
    params::{
        Matcher, Num, BINARY_OPERATORS, ERROR_VALUE, GOAL, INPUTS, MAX_LENGTH, UNARY_OPERATORS,
    },
};

pub use crate::params::{FRONTIER_DEDUPE_MAX_LVL, GLOBAL_HASH_DEDUPE_MAX_LVL};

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
pub const HAS_UNLIMITED_VAR: bool = has_unlimited_var();

const fn has_unlimited_var() -> bool {
    let mut i = 0usize;
    while i < INPUTS.len() {
        if INPUTS[i].max_uses == u8::MAX {
            return true;
        }
        i += 1;
    }
    false
}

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
pub const FLAG_BOTH_DIRS: u32 = 1 << 5;

#[inline(always)]
pub const fn pack_kernel_flags(
    is_root: bool,
    swap_oi: bool,
    unary2_or_two_step: bool,
    prune_by_hash: bool,
    goal_is_binary: bool,
    both_dirs: bool,
) -> u32 {
    (is_root as u32)
        | ((swap_oi as u32) << 1)
        | ((unary2_or_two_step as u32) << 2)
        | ((prune_by_hash as u32) << 3)
        | ((goal_is_binary as u32) << 4)
        | ((both_dirs as u32) << 5)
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
// Bits 24..31 are otherwise unused (len occupies bits 19..=23). With exactly one
// input variable, its count fits in that byte, so kernels read it from the
// already-loaded meta word instead of a separate var_counts load/store per
// item; multi-variable problems keep the var_counts buffers.
pub const META_VC_SHIFT: u32 = 24;
pub const SINGLE_VAR: bool = NUM_INPUTS == 1;
// Meta bits holding the operator index and precedence. The frontier
// dedupe key masks both out (see kernels/dedupe.rs): in this tree the
// only device use of `meta_op_idx` is the parens test
// `op_idx < OP_INDEX_PARENS.raw()` in unary.rs, and parens items are
// exactly the prec-15 frontier items (binary prec <= 13, unary prec =
// 12). Dedupe keeps the highest-precedence representative for each key,
// so the kept prec bits still decide that parens test.
pub const META_OP_MASK: u32 = 0xFFu32 << META_OP_SHIFT;
pub const META_PREC_MASK: u32 = 0xFFu32;
pub const META_DEDUPE_KEY_MASK: u32 = !(META_OP_MASK | META_PREC_MASK);

// Within-frontier flush dedupe (see kernels/dedupe.rs): levels
// <= FRONTIER_DEDUPE_MAX_LVL with at least DEDUPE_MIN_COUNT items are
// deduped at flush entry. Larger batches are processed in slices of
// DEDUPE_SLICE_ITEMS items (fresh mark table per slice); survivors are
// compacted within a slice in chunks of DEDUPE_CHUNK_ITEMS items through
// fixed-size scratch sized in `ensure_dedupe_scratch`.
pub const DEDUPE_MIN_COUNT: usize = 16_384;
pub const DEDUPE_SLICE_ITEMS: usize = 16_777_216; // 2^24
pub const DEDUPE_CHUNK_ITEMS: usize = 262_144;
pub const DEDUPE_HASH_META_MIX: u64 = 0x9e37_79b9_7f4a_7c15;
pub const DEDUPE_HASH_VC_MIX: u64 = 0xc2b2_ae3d_27d4_eb4f;
// Sentinel slot index for items whose mark probe was exhausted (kept
// unconditionally, matching the safe baseline direction).
pub const DEDUPE_NO_SLOT: u32 = u32::MAX;
// Sentinel slot index for items outranked by an exact-key owner during
// marking (dropped without a second random table lookup in compaction).
pub const DEDUPE_DROP: u32 = u32::MAX - 1;
// The dedupe mark table is sized next_pow2(items) (1x load-factor scaling),
// so its load factor stays below 1. Slots are 4B u32 (owner index + 1); the
// 2^26-slot cap (256 MiB) bounds the grow-only buffer for sliced batches.
// Exactness does not depend on table size: every hit is fully verified, and
// probe exhaustion defaults to keep=1 (baseline behaviour). This is a
// different table from the leaf_fast out0 hash below (load <= 1/8).
pub const DEDUPE_TABLE_MAX_SLOTS: usize = 1 << 26;

/// Effective mark-table length for `items` deduped items (a whole
/// in-band batch, one slice, or the whole-count buffer sizing):
/// next_pow2(items) (floor 1024), hard-capped at
/// DEDUPE_TABLE_MAX_SLOTS. Both pow2, so the mask trick still holds.
#[inline(always)]
pub fn dedupe_table_len_for(items: usize) -> usize {
    items
        .max(1024)
        .next_power_of_two()
        .min(DEDUPE_TABLE_MAX_SLOTS)
}

// Hash table / Bloom filter layout.
// Global-hash slots are interleaved pairs of u64:
//   word 0: full 64-bit output-vector hash (u64::MAX = empty)
//   word 1: prec (bits 0..8) | flat global cache index (bits 8..64) of
//           the cached expr this slot was built from (its position in
//           flat_cache / GPU order).
// The flat index lets the device fully verify a candidate against the
// cached expr's output (all GOAL_LEN dims, via cache_lvl_info base/stride
// plus a level scan over per-level counts) on a hash hit, so pruning is
// exact despite the single 64-bit hash: collisions cost a failed verify,
// never a wrong prune.
//
// The per-level out0 hash (used only by `k_bin_leaf_fast`) instead packs
// one entry per u64 slot, linear probing:
//   slot = (bucket_idx << 32) | fingerprint, empty = u64::MAX
//   fingerprint = low 32 bits of the bucket's out0 — for 32-bit Num that
//     is every bit, so an fp hit is an exact out0 hit with no second load;
//     wider Num truncates the fp, so that path verifies against bkt_out0
//   index = fmix32(fingerprint) & mask; load factor <= 1/8
//   (hash_cap = next_pow2(max(nb*8, 16)))
pub const OUT0_HASH_EMPTY: u64 = u64::MAX;
pub const FMIX32_MUL1: u32 = 0x85eb_ca6b;
pub const FMIX32_MUL2: u32 = 0xc2b2_ae35;
pub const GLOBAL_HASH_EMPTY: u64 = u64::MAX;
pub const HASH_SLOT_WORDS: usize = 2;
pub const GH_GID_SHIFT: u64 = 8;
pub const HASH_PREC_MASK: u64 = 0xFFu64;
// Murmur3 fmix64 finalizer constants for the 64-bit vector hash.
pub const HASH_FMIX1: u64 = 0xff51_afd7_ed55_8ccd;
pub const HASH_FMIX2: u64 = 0xc4ce_b9fe_1a85_ec53;
pub const BLOOM_MAX_WORDS: usize = 262144; // 1 MiB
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

/// Fingerprint stored in the low 32 bits of a packed out0-hash slot:
/// the low 32 bits of `num_to_u64(out0)`. Exact out0 bits for 32-bit
/// Num (i32 here); truncated for 64-bit Num (device then verifies).
#[inline(always)]
pub fn out0_fingerprint_host(v: Num) -> u32 {
    num_to_u64(v) as u32
}

/// Murmur3 fmix32 finalizer, host mirror of device `fmix32`. Used only
/// as the out0-hash index hash (replaces splitmix64 there): the caller
/// masks with the table mask, so only mixing quality matters.
#[inline(always)]
pub fn fmix32_host(mut h: u32) -> u32 {
    h ^= h >> 16;
    h = h.wrapping_mul(FMIX32_MUL1);
    h ^= h >> 13;
    h = h.wrapping_mul(FMIX32_MUL2);
    h ^= h >> 16;
    h
}

#[inline(always)]
pub fn pack_out0_hash_slot_host(bucket_idx: usize, fingerprint: u32) -> u64 {
    debug_assert!(bucket_idx < u32::MAX as usize);
    ((bucket_idx as u64) << 32) | (fingerprint as u64)
}

/// 64-bit output-vector hash, identical on host and device: rotate-xor
/// accumulation (each dimension enters at a distinct rotation) followed
/// by one fmix64 finalizer (2 u64 multiplies). Hash quality affects only
/// the Bloom/probe hit rate — hits are fully verified in
/// `is_pruned_by_global_hash`, so collisions never prune wrongly.
#[inline(always)]
pub fn gpu_hash_vec64_host(vals: &[Num]) -> u64 {
    let mut h = HASH_GAMMA;
    for &v in vals {
        h ^= num_to_u64(v);
        h = h.rotate_left(27);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(HASH_FMIX1);
    h ^= h >> 33;
    h = h.wrapping_mul(HASH_FMIX2);
    h ^= h >> 33;
    h
}

#[inline(always)]
pub fn pack_meta_host(
    prec: u8,
    op_idx: u8,
    is_lit: bool,
    ok_before: bool,
    ok_after: bool,
    len: usize,
    vc_packed: u64,
) -> u32 {
    let mut m = (prec as u32)
        | ((op_idx as u32) << META_OP_SHIFT)
        | ((is_lit as u32) << META_LIT_BIT)
        | ((ok_before as u32) << META_OK_BEF_BIT)
        | ((ok_after as u32) << META_OK_AFT_BIT)
        | ((len as u32) << META_LEN_SHIFT);
    if SINGLE_VAR {
        m |= ((vc_packed as u32) & 0xFF) << META_VC_SHIFT;
    }
    m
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
pub fn pack_global_hash_word1_host(prec: u8, flat_gid: u64) -> u64 {
    debug_assert!(
        flat_gid < 1u64 << (64 - GH_GID_SHIFT),
        "flat cache index exceeds slot field"
    );
    (prec as u64) | (flat_gid << GH_GID_SHIFT)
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
pub fn bkt_range_start(r64: u64) -> u32 {
    u32::cast_from(r64)
}

#[cube]
pub fn bkt_range_len(r64: u64) -> u32 {
    u32::cast_from(r64 >> 32u64)
}

/// Fingerprint in the low 32 bits of a packed out0-hash slot; must
/// match `out0_fingerprint_host` exactly (low 32 bits of the unsigned
/// representation of the target). For 64-bit Num it truncates, which
/// is why the non-32-bit lookup path still verifies against `bkt_out0`.
#[cube]
pub fn out0_fingerprint(target: Num) -> u32 {
    u32::cast_from(UNum::cast_from(target))
}

/// Murmur3 fmix32 finalizer; must match `fmix32_host` exactly.
/// Replaces splitmix64 as the out0-hash index hash (caller masks).
#[cube]
pub fn fmix32(mut h: u32) -> u32 {
    h ^= h >> 16u32;
    h *= comptime!(FMIX32_MUL1);
    h ^= h >> 13u32;
    h *= comptime!(FMIX32_MUL2);
    h ^= h >> 16u32;
    h
}

#[cube]
pub fn gpu_hash_finalize(mut h: u64) -> u64 {
    h ^= h >> 33u64;
    h *= comptime!(HASH_FMIX1);
    h ^= h >> 33u64;
    h *= comptime!(HASH_FMIX2);
    h ^= h >> 33u64;
    h
}

/// 64-bit output-vector hash; must match `gpu_hash_vec64_host` exactly
/// (rotate-left-by-27 written as shift-or, fmix64 finalizer).
#[cube]
pub fn gpu_hash_vec64(v: &mut Array<Num>) -> u64 {
    let mut h = u64::cast_from(comptime!(HASH_GAMMA));
    for d in 0usize..comptime!(GOAL_LEN) {
        h ^= u64::cast_from(UNum::cast_from(v[d]));
        h = (h << 27u64) | (h >> 37u64);
    }
    gpu_hash_finalize(h)
}

#[cube]
pub fn pack_meta(
    prec: u8,
    op_idx: u8,
    is_lit: bool,
    ok_before: bool,
    ok_after: bool,
    len: u8,
    vc_packed: u64,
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
    m |= u32::cast_from(len) << comptime!(META_LEN_SHIFT);
    if comptime!(SINGLE_VAR) {
        m |= (u32::cast_from(vc_packed) & 0xFFu32) << comptime!(META_VC_SHIFT);
    }
    m
}

/// Var-count for an item whose meta word is already loaded. In the
/// single-variable case the count rides in meta bits 24..31 and the
/// var_counts buffer is never touched; otherwise fall back to the buffer.
#[cube]
pub fn gpu_load_vc(meta: u32, vc_buf: &[u64], idx: usize) -> u64 {
    let mut vc = 0u64;
    if comptime!(SINGLE_VAR) {
        vc = u64::cast_from((meta >> comptime!(META_VC_SHIFT)) & 0xFFu32);
    } else {
        vc = vc_buf[idx];
    }
    vc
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
    if comptime!(SINGLE_VAR) {
        // Single packed byte in the low byte; whole-word compare is exact.
        let min_c = comptime!(MIN_USES_PACKED);
        if vc < min_c {
            missing = u32::cast_from(min_c - vc);
        }
    } else {
        #[unroll]
        for i in 0usize..comptime!(NUM_INPUTS) {
            let shift = u64::cast_from(i) * 8u64;
            let c = u32::cast_from((vc >> shift) & 0xFFu64);
            let m = u32::cast_from((comptime!(MIN_USES_PACKED) >> shift) & 0xFFu64);
            if m > c {
                missing += m - c;
            }
        }
    }
    let mut ok = false;
    if comptime!(BINARY_OPERATORS.is_empty()) {
        ok = missing == 0u32 && length <= comptime!(MAX_LENGTH as u32);
    } else {
        ok = length
            + missing
                * comptime!(1u32.saturating_add(MIN_BINARY_OP_LEN.min(u32::MAX as usize) as u32))
            <= comptime!(MAX_LENGTH as u32);
    }
    ok
}

#[cube]
pub fn gpu_add_var_counts(vc1: u64, vc2: u64, length: u32) -> VcResult {
    let sum = vc1 + vc2;
    let mut ok = true;
    if comptime!(SINGLE_VAR) {
        // Both operands have zero bytes above byte 0 (host packing, meta
        // byte extraction, and inductive sums preserve this), so the
        // whole-word sum compared against max_uses also catches byte
        // overflow (sum >= 256) correctly.
        ok = sum <= comptime!(MAX_USES_PACKED);
    } else {
        #[unroll]
        for i in 0usize..comptime!(NUM_INPUTS) {
            let shift = u64::cast_from(i) * 8u64;
            let c = u32::cast_from((sum >> shift) & 0xFFu64);
            let mx = u32::cast_from((comptime!(MAX_USES_PACKED) >> shift) & 0xFFu64);
            if c > mx {
                ok = false;
            }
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
    if comptime!(SINGLE_VAR) {
        ok = vc >= comptime!(MIN_USES_PACKED);
    } else {
        #[unroll]
        for i in 0usize..comptime!(NUM_INPUTS) {
            let shift = u64::cast_from(i) * 8u64;
            let c = u32::cast_from((vc >> shift) & 0xFFu64);
            let m = u32::cast_from((comptime!(MIN_USES_PACKED) >> shift) & 0xFFu64);
            if c < m {
                ok = false;
            }
        }
    }
    ok
}

#[cube]
pub fn gpu_all_max_uses(vc: u64) -> bool {
    let mut ok = true;
    if comptime!(SINGLE_VAR) {
        ok = vc == comptime!(MAX_USES_PACKED);
    } else {
        #[unroll]
        for i in 0usize..comptime!(NUM_INPUTS) {
            let shift = u64::cast_from(i) * 8u64;
            let c = u32::cast_from((vc >> shift) & 0xFFu64);
            let mx = u32::cast_from((comptime!(MAX_USES_PACKED) >> shift) & 0xFFu64);
            if c != mx {
                ok = false;
            }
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
