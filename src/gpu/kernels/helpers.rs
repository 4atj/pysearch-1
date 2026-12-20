#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::super::matcher::*;
use super::super::ops::*;
use super::dispatch::*;
use crate::matcher::Match as _;
use crate::operator::OP_BINARY_INDEX_TABLE;
use crate::params::{GpuMatcher, Matcher, Num, MAX_CACHE_LENGTH};

#[cube]
pub(super) fn load_src_out0(
    is_root: bool,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    outer_base: usize,
    idx: usize,
) -> Num {
    if is_root {
        cache_out_dims[outer_base + idx]
    } else {
        outer_dims[idx]
    }
}

#[cube]
pub(super) fn load_src_id(is_root: bool, outer_global_id_base: u32, idx: usize) -> u32 {
    if is_root {
        outer_global_id_base + u32::cast_from(idx)
    } else {
        comptime!(FRONTIER_ID_BIT) + u32::cast_from(idx)
    }
}

#[cube]
pub(super) fn load_outer_dim(
    is_root: bool,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    outer_base: usize,
    outer_stride: usize,
    idx: usize,
    d: usize,
) -> Num {
    if is_root {
        cache_out_dims[outer_base + d * outer_stride + idx]
    } else {
        outer_dims[d * outer_stride + idx]
    }
}

#[cube]
pub(super) fn lookup_out0_bucket(
    bkt_out0: &[Num],
    out0_hash: &[u64],
    num_buckets: usize,
    out0_hash_mask: u32,
    target: Num,
) -> i32 {
    // Packed-u64 slots: one 8B load per probe. For 32-bit Num the
    // fingerprint is all bits of out0, so an fp hit is exact and the
    // dependent `bkt_out0[b_idx]` verify load is skipped; wider Num
    // truncates the fp, so that path keeps the verify load. Load
    // <= 1/8 guarantees an empty (u64::MAX) slot ends the probe.
    let mut found = i32::from_int(-1);
    if num_buckets != 0usize {
        let fp = out0_fingerprint(target);
        let mut pos = fmix32(fp) & out0_hash_mask;
        let mut done = false;
        while !done {
            let slot = out0_hash[pos as usize];
            if slot == comptime!(OUT0_HASH_EMPTY) {
                done = true;
            } else if u32::cast_from(slot) == fp {
                if comptime!(NUM_BITS == 32) {
                    found = i32::cast_from(u32::cast_from(slot >> 32u64));
                    done = true;
                } else {
                    let b_idx = u32::cast_from(slot >> 32u64);
                    if bkt_out0[b_idx as usize] == target {
                        found = i32::cast_from(b_idx);
                        done = true;
                    } else {
                        pos = (pos + 1u32) & out0_hash_mask;
                    }
                }
            } else {
                pos = (pos + 1u32) & out0_hash_mask;
            }
        }
    }
    found
}

#[cube]
pub(super) fn is_pruned_by_global_hash(
    out_vec: &mut Array<Num>,
    prec: u8,
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
) -> bool {
    // One cheap 64-bit hash drives both the Bloom pre-check and the table
    // probe. A slot prunes only when its stored precedence dominates AND
    // the candidate output fully equals that cached expr's output
    // (verified against the cache SoA via the slot's flat cache index
    // and cache_lvl_info base/stride), so pruning is exact — the same
    // semantics as the CPU hashset prune in `save_bucket` — and hash
    // collisions can waste a verify but never prune wrongly. The verify
    // loop runs only on Bloom+hash hits, i.e. true cache duplicates.
    let h = gpu_hash_vec64(out_vec);
    let w_idx = (u32::cast_from(h) & bloom_word_mask) as usize;
    let b1 = u32::cast_from(h >> comptime!(BLOOM_SHIFT_1)) & comptime!(BLOOM_BIT_MASK);
    let b2 = u32::cast_from(h >> comptime!(BLOOM_SHIFT_2)) & comptime!(BLOOM_BIT_MASK);
    let bmask = (1u32 << b1) | (1u32 << b2);
    let mut pruned = false;

    if (hash_bloom[w_idx] & bmask) == bmask {
        let mut pos = u32::cast_from(h) & global_hash_mask;
        let prec_u64 = u64::cast_from(prec);
        let mut done = false;
        while !done {
            let p = (pos as usize) * comptime!(HASH_SLOT_WORDS);
            let w0 = global_hash[p];
            if w0 == comptime!(GLOBAL_HASH_EMPTY) {
                done = true;
            } else if w0 == h {
                let w1 = global_hash[p + 1usize];
                if (w1 & comptime!(HASH_PREC_MASK)) >= prec_u64 {
                    // Flat gid -> (level, idx-in-level): levels are
                    // contiguous gid segments in ascending order (the
                    // order rebuild_cache_out_dims lays out lvl_info),
                    // so scan per-level counts until gid falls in range.
                    // Runs only on hash hits.
                    let gid = w1 >> comptime!(GH_GID_SHIFT);
                    let mut acc = 0u64;
                    let mut base = 0usize;
                    let mut stride = 0usize;
                    let mut idx = 0usize;
                    let mut lvl = 1usize;
                    let mut found = false;
                    while !found && lvl < comptime!(MAX_GPU_LEVELS) {
                        let cnt = cache_lvl_info[lvl * 2usize + 1usize];
                        if gid < acc + cnt {
                            base = u32::cast_from(cache_lvl_info[lvl * 2usize]) as usize;
                            stride = u32::cast_from(cnt) as usize;
                            idx = u32::cast_from(gid - acc) as usize;
                            found = true;
                        } else {
                            acc += cnt;
                            lvl += 1usize;
                        }
                    }
                    let mut same = found;
                    for d in 0usize..comptime!(GOAL_LEN) {
                        if same && cache_out_dims[base + d * stride + idx] != out_vec[d] {
                            same = false;
                        }
                    }
                    if same {
                        pruned = true;
                        done = true;
                    } else {
                        pos = (pos + 1u32) & global_hash_mask;
                    }
                } else {
                    pos = (pos + 1u32) & global_hash_mask;
                }
            } else {
                pos = (pos + 1u32) & global_hash_mask;
            }
        }
    }
    pruned
}

#[cube]
pub(super) fn record_root_match(
    root_kind: u8,
    root_op_idx: u8,
    root_l: u32,
    root_r: u32,
    has_trailing_unary: bool,
    trailing_u_op_idx: u8,
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let slot = Atomic::fetch_add(&match_count[0usize], 1u32) as usize;
    if slot < comptime!(MAX_GPU_MATCHES) {
        let base = slot * comptime!(MATCH_STRIDE);
        let mut n_steps = 0u32;
        if has_trailing_unary {
            let sb = base + comptime!(MATCH_HEADER_WORDS);
            matches[sb] =
                comptime!(KIND_STEP_UNARY as u32) | (u32::cast_from(trailing_u_op_idx) << 8u32);
            matches[sb + 1usize] = 0u32;
            n_steps = 1u32;
        }
        matches[base] =
            n_steps | (u32::cast_from(root_kind) << 8u32) | (u32::cast_from(root_op_idx) << 16u32);
        matches[base + 1usize] = root_l;
        matches[base + 2usize] = root_r;
    }
}

#[cube]
pub(super) fn record_frontier_match(
    cur_len: u32,
    cur_idx: u32,
    leaf_kind: u8,
    leaf_op_idx: u8,
    leaf_cached: u32,
    has_trailing_unary: bool,
    trailing_u_op_idx: u8,
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let slot = Atomic::fetch_add(&match_count[0usize], 1u32) as usize;
    if slot < comptime!(MAX_GPU_MATCHES) {
        let base = slot * comptime!(MATCH_STRIDE);
        let mut n_steps = 0u32;
        if has_trailing_unary {
            let sb = base + comptime!(MATCH_HEADER_WORDS);
            matches[sb] =
                comptime!(KIND_STEP_UNARY as u32) | (u32::cast_from(trailing_u_op_idx) << 8u32);
            matches[sb + 1usize] = 0u32;
            n_steps += 1u32;
        }
        let sb =
            base + comptime!(MATCH_HEADER_WORDS) + (n_steps as usize) * comptime!(MATCH_STEP_WORDS);
        matches[sb] = u32::cast_from(leaf_kind) | (u32::cast_from(leaf_op_idx) << 8u32);
        matches[sb + 1usize] = leaf_cached;
        n_steps += 1u32;

        let mut p_len = cur_len;
        let mut p_idx = cur_idx;
        let mut rk = 0u32;
        let mut rop = 0u32;
        let mut rl = 0u32;
        let mut rr = 0u32;
        let mut done = false;
        while !done && p_len > comptime!(MAX_CACHE_LENGTH as u32) {
            let tb = trace_bases[p_len as usize] as usize;
            let tp = (tb + p_idx as usize) * comptime!(TRACE_WORDS);
            let tr_l = frontier_traces[tp];
            let tr_r = frontier_traces[tp + 1usize];
            let tr_meta = frontier_traces[tp + 2usize];
            let tr_kind = tr_meta & 0xFFu32;
            let tr_op = (tr_meta >> 8u32) & 0xFFu32;
            let tr_parent_len = (tr_meta >> 16u32) & 0xFFu32;
            if tr_kind <= comptime!(KIND_ROOT_PARENS as u32) {
                rk = tr_kind;
                rop = tr_op;
                rl = tr_l;
                rr = tr_r;
                done = true;
            } else {
                let cached = if tr_kind == comptime!(KIND_STEP_BIN_R as u32) {
                    tr_r
                } else if tr_kind == comptime!(KIND_STEP_BIN_L as u32) {
                    tr_l
                } else {
                    0u32
                };
                let sb2 = base
                    + comptime!(MATCH_HEADER_WORDS)
                    + (n_steps as usize) * comptime!(MATCH_STEP_WORDS);
                matches[sb2] = tr_kind | (tr_op << 8u32);
                matches[sb2 + 1usize] = cached;
                n_steps += 1u32;
                p_idx = if tr_kind == comptime!(KIND_STEP_BIN_R as u32) {
                    tr_l
                } else {
                    tr_r
                };
                p_len = tr_parent_len;
            }
        }
        matches[base] = n_steps | (rk << 8u32) | (rop << 16u32);
        matches[base + 1usize] = rl;
        matches[base + 2usize] = rr;
    }
}

#[cube]
pub(super) fn record_frontier_match_rw(
    cur_len: u32,
    cur_idx: u32,
    leaf_kind: u8,
    leaf_op_idx: u8,
    leaf_cached: u32,
    frontier_traces: &mut [u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let slot = Atomic::fetch_add(&match_count[0usize], 1u32) as usize;
    if slot < comptime!(MAX_GPU_MATCHES) {
        let base = slot * comptime!(MATCH_STRIDE);
        let sb = base + comptime!(MATCH_HEADER_WORDS);
        matches[sb] = u32::cast_from(leaf_kind) | (u32::cast_from(leaf_op_idx) << 8u32);
        matches[sb + 1usize] = leaf_cached;
        let mut n_steps = 1u32;

        let mut p_len = cur_len;
        let mut p_idx = cur_idx;
        let mut rk = 0u32;
        let mut rop = 0u32;
        let mut rl = 0u32;
        let mut rr = 0u32;
        let mut done = false;
        while !done && p_len > comptime!(MAX_CACHE_LENGTH as u32) {
            let tb = trace_bases[p_len as usize] as usize;
            let tp = (tb + p_idx as usize) * comptime!(TRACE_WORDS);
            let tr_l = frontier_traces[tp];
            let tr_r = frontier_traces[tp + 1usize];
            let tr_meta = frontier_traces[tp + 2usize];
            let tr_kind = tr_meta & 0xFFu32;
            let tr_op = (tr_meta >> 8u32) & 0xFFu32;
            let tr_parent_len = (tr_meta >> 16u32) & 0xFFu32;
            if tr_kind <= comptime!(KIND_ROOT_PARENS as u32) {
                rk = tr_kind;
                rop = tr_op;
                rl = tr_l;
                rr = tr_r;
                done = true;
            } else {
                let cached = if tr_kind == comptime!(KIND_STEP_BIN_R as u32) {
                    tr_r
                } else if tr_kind == comptime!(KIND_STEP_BIN_L as u32) {
                    tr_l
                } else {
                    0u32
                };
                let sb2 = base
                    + comptime!(MATCH_HEADER_WORDS)
                    + (n_steps as usize) * comptime!(MATCH_STEP_WORDS);
                matches[sb2] = tr_kind | (tr_op << 8u32);
                matches[sb2 + 1usize] = cached;
                n_steps += 1u32;
                p_idx = if tr_kind == comptime!(KIND_STEP_BIN_R as u32) {
                    tr_l
                } else {
                    tr_r
                };
                p_len = tr_parent_len;
            }
        }
        matches[base] = n_steps | (rk << 8u32) | (rop << 16u32);
        matches[base + 1usize] = rl;
        matches[base + 2usize] = rr;
    }
}

#[cube]
fn bin_tail_dim_val(
    #[comptime] op_pos: usize,
    #[comptime] has_unary: bool,
    #[comptime] uop_pos: usize,
    l_is_frontier: bool,
    r_is_frontier: bool,
    cache_out_dims: &[Num],
    frontier_dims: &[Num],
    l_base: usize,
    l_stride: usize,
    l_idx: usize,
    r_base: usize,
    r_stride: usize,
    r_idx: usize,
    d: usize,
) -> BinResult {
    let lo = if l_is_frontier {
        frontier_dims[d * l_stride + l_idx]
    } else {
        cache_out_dims[l_base + d * l_stride + l_idx]
    };
    let ro = if r_is_frontier {
        frontier_dims[d * r_stride + r_idx]
    } else {
        cache_out_dims[r_base + d * r_stride + r_idx]
    };
    let res = gpu_bin_apply_(op_pos, lo, ro);
    let mut val = res.val;
    if res.ok && comptime!(has_unary) {
        val = gpu_unary_apply_(uop_pos, res.val);
    }
    BinResult { ok: res.ok, val }
}

// Scalar early dimension rejection: evaluates dim0 and then walks
// dims 1..GOAL_LEN, short-circuiting immediately on the first failing
// dimension. Used by MATCH_1BY1 callers that can reject a candidate before
// loading its metadata/var-count fields or final matcher state. Kept as a
// scalar loop: compile-time tile unrolling bloated the hot leaf kernels.
#[cube]
pub(super) fn bin_tail_dims_match_early(
    #[comptime] op_pos: usize,
    #[comptime] has_unary: bool,
    #[comptime] uop_pos: usize,
    l_is_frontier: bool,
    r_is_frontier: bool,
    cache_out_dims: &[Num],
    frontier_dims: &[Num],
    l_base: usize,
    l_stride: usize,
    l_idx: usize,
    r_base: usize,
    r_stride: usize,
    r_idx: usize,
    r0_val: Num,
    goal: &[Num],
    inputs: &[Num],
) -> bool {
    let mut m = GpuMatcher::new();
    let mut ok = m.match_one(0usize, r0_val, goal, inputs);
    let mut d = 1usize;
    while ok && d < comptime!(GOAL_LEN) {
        let r = bin_tail_dim_val(
            op_pos,
            has_unary,
            uop_pos,
            l_is_frontier,
            r_is_frontier,
            cache_out_dims,
            frontier_dims,
            l_base,
            l_stride,
            l_idx,
            r_base,
            r_stride,
            r_idx,
            d,
        );
        if !r.ok || !m.match_one(d, r.val, goal, inputs) {
            ok = false;
        }
        d += 1usize;
    }
    ok
}

#[cube]
pub(super) fn bin_tail_final_match(
    #[comptime] has_unary: bool,
    final_op_idx: u8,
    el_meta: u32,
    er_meta: u32,
    el_vc: u64,
    er_vc: u64,
    goal: &[Num],
    inputs: &[Num],
) -> bool {
    let mut m = GpuMatcher::new();
    m.match_final(
        comptime!(!has_unary),
        final_op_idx,
        el_meta,
        er_meta,
        el_vc,
        er_vc,
        goal,
        inputs,
    )
}

#[cube]
pub(super) fn check_bin_tail_match(
    #[comptime] op_pos: usize,
    #[comptime] has_unary: bool,
    #[comptime] uop_pos: usize,
    l_is_frontier: bool,
    r_is_frontier: bool,
    cache_out_dims: &[Num],
    frontier_dims: &[Num],
    l_base: usize,
    l_stride: usize,
    l_idx: usize,
    r_base: usize,
    r_stride: usize,
    r_idx: usize,
    r0_val: Num,
    goal: &[Num],
    inputs: &[Num],
    final_op_idx: u8,
    el_meta: u32,
    er_meta: u32,
    el_vc: u64,
    er_vc: u64,
) -> bool {
    let mut ok = true;
    if comptime!(Matcher::MATCH_1BY1) {
        let mut m = GpuMatcher::new();
        if !m.match_one(0usize, r0_val, goal, inputs) {
            ok = false;
        }
        if comptime!(UNROLL_GOAL_DIMS) {
            #[unroll]
            for d in 1usize..comptime!(GOAL_LEN) {
                if ok {
                    let r = bin_tail_dim_val(
                        op_pos,
                        has_unary,
                        uop_pos,
                        l_is_frontier,
                        r_is_frontier,
                        cache_out_dims,
                        frontier_dims,
                        l_base,
                        l_stride,
                        l_idx,
                        r_base,
                        r_stride,
                        r_idx,
                        d,
                    );
                    if !r.ok || !m.match_one(d, r.val, goal, inputs) {
                        ok = false;
                    }
                }
            }
        } else {
            let mut d = 1usize;
            while ok && d < comptime!(GOAL_LEN) {
                let r = bin_tail_dim_val(
                    op_pos,
                    has_unary,
                    uop_pos,
                    l_is_frontier,
                    r_is_frontier,
                    cache_out_dims,
                    frontier_dims,
                    l_base,
                    l_stride,
                    l_idx,
                    r_base,
                    r_stride,
                    r_idx,
                    d,
                );
                if !r.ok || !m.match_one(d, r.val, goal, inputs) {
                    ok = false;
                }
                d += 1usize;
            }
        }
        if ok {
            ok = m.match_final(
                comptime!(!has_unary),
                final_op_idx,
                el_meta,
                er_meta,
                el_vc,
                er_vc,
                goal,
                inputs,
            );
        }
    } else {
        let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
        out_buf[0usize] = r0_val;
        if comptime!(UNROLL_GOAL_ARRAYS) {
            #[unroll]
            for d in 1usize..comptime!(GOAL_LEN) {
                if ok {
                    let r = bin_tail_dim_val(
                        op_pos,
                        has_unary,
                        uop_pos,
                        l_is_frontier,
                        r_is_frontier,
                        cache_out_dims,
                        frontier_dims,
                        l_base,
                        l_stride,
                        l_idx,
                        r_base,
                        r_stride,
                        r_idx,
                        d,
                    );
                    if !r.ok {
                        ok = false;
                    } else {
                        out_buf[d] = r.val;
                    }
                }
            }
        } else {
            let mut d = 1usize;
            while ok && d < comptime!(GOAL_LEN) {
                let r = bin_tail_dim_val(
                    op_pos,
                    has_unary,
                    uop_pos,
                    l_is_frontier,
                    r_is_frontier,
                    cache_out_dims,
                    frontier_dims,
                    l_base,
                    l_stride,
                    l_idx,
                    r_base,
                    r_stride,
                    r_idx,
                    d,
                );
                if !r.ok {
                    ok = false;
                } else {
                    out_buf[d] = r.val;
                }
                d += 1usize;
            }
        }
        if ok {
            ok = gpu_match_vec(
                &mut out_buf,
                goal,
                inputs,
                comptime!(!has_unary),
                final_op_idx,
                el_meta,
                er_meta,
                el_vc,
                er_vc,
            );
        }
    }
    ok
}

#[cube]
pub(super) fn check_leaf_bucket(
    #[comptime] op_pos: usize,
    is_root: bool,
    is_backward: bool,
    b_start: u32,
    b_len: u32,
    r0_val: Num,
    outer_meta: u32,
    outer_vc: u64,
    outer_id: u32,
    outer_len: u32,
    outer_base: usize,
    outer_stride: usize,
    outer_idx: usize,
    target_len: u32,
    cache_out_dims: &[Num],
    outer_dims: &[Num],
    inner_base: usize,
    inner_count: usize,
    inner_meta_buf: &[u32],
    inner_vc_buf: &[u64],
    inner_global_id_base: u32,
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let op_idx = comptime!(OP_BINARY_INDEX_TABLE[op_pos].raw());
    let outer_lit = meta_is_literal(outer_meta);
    let end = (b_start + b_len) as usize;
    let l_is_f = if is_backward { false } else { !is_root };
    let r_is_f = if is_backward { !is_root } else { false };
    let lb = if is_backward { inner_base } else { outer_base };
    let ls = if is_backward {
        inner_count
    } else {
        outer_stride
    };
    let rb = if is_backward { outer_base } else { inner_base };
    let rs = if is_backward {
        outer_stride
    } else {
        inner_count
    };
    for j in (b_start as usize)..end {
        let li = if is_backward { j } else { outer_idx };
        let ri = if is_backward { outer_idx } else { j };
        // Cheap arithmetic rejection comes before any metadata/var-count work:
        // most same-out0 candidates fail a tail dimension, so avoid loading
        // inner meta/vc and checking structural applicability for them.
        let mut dims_ok = true;
        if comptime!(Matcher::MATCH_1BY1) {
            dims_ok = bin_tail_dims_match_early(
                op_pos,
                false,
                0usize,
                l_is_f,
                r_is_f,
                cache_out_dims,
                outer_dims,
                lb,
                ls,
                li,
                rb,
                rs,
                ri,
                r0_val,
                goal,
                inputs,
            );
        }
        if dims_ok {
            let inner_meta = inner_meta_buf[j];
            if !(outer_lit && meta_is_literal(inner_meta)) {
                let inner_id = inner_global_id_base + u32::cast_from(j);
                let can = if is_backward {
                    gpu_bin_can_apply(op_pos, inner_meta, inner_id, outer_meta, outer_id)
                } else {
                    gpu_bin_can_apply(op_pos, outer_meta, outer_id, inner_meta, inner_id)
                };
                if can {
                    let inner_vc = gpu_load_vc(inner_meta, inner_vc_buf, j);
                    let vc_res = gpu_add_var_counts(outer_vc, inner_vc, target_len);
                    if vc_res.ok && gpu_uses_required_vars(vc_res.vc) {
                        let el_meta = if is_backward { inner_meta } else { outer_meta };
                        let er_meta = if is_backward { outer_meta } else { inner_meta };
                        let el_vc = if is_backward { inner_vc } else { outer_vc };
                        let er_vc = if is_backward { outer_vc } else { inner_vc };
                        let mut ok_tail = false;
                        if comptime!(Matcher::MATCH_1BY1) {
                            ok_tail = bin_tail_final_match(
                                false, op_idx, el_meta, er_meta, el_vc, er_vc, goal, inputs,
                            );
                        } else {
                            ok_tail = check_bin_tail_match(
                                op_pos,
                                false,
                                0usize,
                                l_is_f,
                                r_is_f,
                                cache_out_dims,
                                outer_dims,
                                lb,
                                ls,
                                li,
                                rb,
                                rs,
                                ri,
                                r0_val,
                                goal,
                                inputs,
                                op_idx,
                                el_meta,
                                er_meta,
                                el_vc,
                                er_vc,
                            );
                        }
                        if ok_tail {
                            if is_root {
                                let rl = if is_backward { inner_id } else { outer_id };
                                let rr = if is_backward { outer_id } else { inner_id };
                                record_root_match(
                                    comptime!(KIND_ROOT_BIN),
                                    op_idx,
                                    rl,
                                    rr,
                                    false,
                                    0u8,
                                    matches,
                                    match_count,
                                );
                            } else {
                                let step_kind = if is_backward {
                                    comptime!(KIND_STEP_BIN_L)
                                } else {
                                    comptime!(KIND_STEP_BIN_R)
                                };
                                record_frontier_match(
                                    outer_len,
                                    u32::cast_from(outer_idx),
                                    step_kind,
                                    op_idx,
                                    inner_id,
                                    false,
                                    0u8,
                                    frontier_traces,
                                    trace_bases,
                                    matches,
                                    match_count,
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[cube]
pub(super) fn emit_to_frontier(
    out_buf: &mut Array<Num>,
    prec: u8,
    op_idx: u8,
    ok_before: bool,
    ok_after: bool,
    target_len: u32,
    new_vc: u64,
    tr_left: u32,
    tr_right: u32,
    tr_kind: u8,
    tr_parent_len: u8,
    prune_by_hash: bool,
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    dst_dims: &mut [Num],
    dst_meta: &mut [u32],
    dst_vc: &mut [u64],
    dst_cap: usize,
    dst_count: &[Atomic<u32>],
    frontier_traces: &mut [u32],
    dst_trace_base: usize,
    goal: &[Num],
) {
    let mut should_push = true;
    if prune_by_hash {
        if is_pruned_by_global_hash(
            out_buf,
            prec,
            hash_bloom,
            bloom_word_mask,
            global_hash,
            global_hash_mask,
            cache_out_dims,
            cache_lvl_info,
        ) {
            should_push = false;
        }
    }
    if should_push {
        if comptime!(!HAS_UNLIMITED_VAR) {
            if target_len <= comptime!(Matcher::MAX_CONFLICT_LENGTH as u32) {
                if gpu_all_max_uses(new_vc) {
                    let mut matcher = GpuMatcher::new();
                    if matcher.output_has_conflict(out_buf, goal) {
                        should_push = false;
                    }
                }
            }
        }
    }
    if should_push {
        let slot = Atomic::fetch_add(&dst_count[0usize], 1u32) as usize;
        if slot < dst_cap {
            if comptime!(UNROLL_GOAL_ARRAYS) {
                #[unroll]
                for d in 0usize..comptime!(GOAL_LEN) {
                    dst_dims[d * dst_cap + slot] = out_buf[d];
                }
            } else {
                for d in 0usize..comptime!(GOAL_LEN) {
                    dst_dims[d * dst_cap + slot] = out_buf[d];
                }
            }
            dst_meta[slot] = pack_meta(
                prec,
                op_idx,
                false,
                ok_before,
                ok_after,
                u8::cast_from(target_len),
                new_vc,
            );
            if comptime!(!SINGLE_VAR) {
                dst_vc[slot] = new_vc;
            }
            let tp = (dst_trace_base + slot) * comptime!(TRACE_WORDS);
            frontier_traces[tp] = tr_left;
            frontier_traces[tp + 1usize] = tr_right;
            frontier_traces[tp + 2usize] = u32::cast_from(tr_kind)
                | (u32::cast_from(op_idx) << 8u32)
                | (u32::cast_from(tr_parent_len) << 16u32);
        }
    }
}
