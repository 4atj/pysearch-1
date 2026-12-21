#![allow(unused_assignments)]

use cubecl::prelude::*;

use super::super::matcher::*;
use super::super::ops::*;
use super::binary::*;
use super::dispatch::*;
use super::helpers::*;
use super::unary::*;
use crate::operator::{OP_INDEX_PARENS, OP_UNARY_INDEX_TABLE};
use crate::params::{Num, MAX_CACHE_LENGTH, MAX_LENGTH, MIN_FUSED_LVL, UNARY_OPERATORS};

// Local trace cache for GPU levels MAX_CACHE_LENGTH+1..MAX_LENGTH: one
// entry per level, TRACE_WORDS words each. Levels up to
// MAX_CACHE_LENGTH live in the CPU cache and are not part of the trace chain.
const LOCAL_TRACE_FIRST_LVL: usize = MAX_CACHE_LENGTH + 1;
const LOCAL_TRACE_LEVELS: usize = MAX_LENGTH.saturating_sub(LOCAL_TRACE_FIRST_LVL);
const LOCAL_TRACE_WORDS: usize = LOCAL_TRACE_LEVELS * TRACE_WORDS;

// The fused tail has up to two local frame levels, MIN_FUSED_LVL..=
// FUSED_FIRST_FRAME_LVL (when MIN_FUSED_LVL == FUSED_FIRST_FRAME_LVL) and
// FUSED_FIRST_FRAME_LVL+1 == FUSED_LAST_FRAME_LVL. Levels from
// FUSED_PRELEAF_LVL..=MAX_LENGTH are always terminal expansions.
const FUSED_FIRST_FRAME_LVL: usize = MAX_LENGTH.saturating_sub(3);
const FUSED_LAST_FRAME_LVL: usize = MAX_LENGTH.saturating_sub(2);
const FUSED_PRELEAF_LVL: usize = MAX_LENGTH.saturating_sub(1);
const FUSED_HAS_FIRST_FRAME: bool = MIN_FUSED_LVL <= FUSED_FIRST_FRAME_LVL;

#[cube]
fn fused_copy_parent_trace(
    parent_level: u32,
    parent_idx: usize,
    global_traces: &[u32],
    global_bases: &[u32],
    traces: &mut Array<u32>,
) {
    let mut plen = parent_level as usize;
    let mut pidx = parent_idx;
    let mut done = false;
    while !done && plen >= LOCAL_TRACE_FIRST_LVL && plen < MAX_LENGTH {
        let gb = global_bases[plen] as usize;
        let tp = (gb + pidx) * comptime!(TRACE_WORDS);
        let tr_l = global_traces[tp];
        let tr_r = global_traces[tp + 1usize];
        let tr_meta = global_traces[tp + 2usize];
        let slot = (plen - LOCAL_TRACE_FIRST_LVL) * comptime!(TRACE_WORDS);
        traces[slot] = tr_l;
        traces[slot + 1usize] = tr_r;
        traces[slot + 2usize] = tr_meta;
        let kind = tr_meta & 0xFFu32;
        if kind <= comptime!(KIND_ROOT_PARENS as u32) {
            done = true;
        } else {
            let parent = if kind == comptime!(KIND_STEP_BIN_R as u32) {
                // Parent index is stored in tr_l for BIN_R.
                traces[slot] = 0u32;
                tr_l
            } else {
                // Parent index is stored in tr_r for BIN_L / unary / parens.
                traces[slot + 1usize] = 0u32;
                tr_r
            };
            pidx = parent as usize;
            plen = ((tr_meta >> 16u32) & 0xFFu32) as usize;
        }
    }
}

#[cube]
fn fused_write_trace(
    traces: &mut Array<u32>,
    target_level: usize,
    tr_l: u32,
    tr_r: u32,
    tr_kind: u8,
    op_idx: u8,
    parent_len: u8,
) {
    let slot = (target_level - LOCAL_TRACE_FIRST_LVL) * comptime!(TRACE_WORDS);
    traces[slot] = tr_l;
    traces[slot + 1usize] = tr_r;
    traces[slot + 2usize] = u32::cast_from(tr_kind)
        | (u32::cast_from(op_idx) << 8u32)
        | (u32::cast_from(parent_len) << 16u32);
}

#[cube]
fn fused_expand_leaf(
    #[comptime] fast_mask: u64,
    #[comptime] bscan_mask: u64,
    is_bwd: bool,
    goal0: Num,
    frame_out0: Num,
    frame_meta: u32,
    frame_vc: u64,
    frame_id: u32,
    frame_prec: u8,
    frame_len: u32,
    target_len: u32,
    inner_level: u32,
    cache_out_dims: &[Num],
    frame_dims: &[Num],
    inner_base: usize,
    inner_count: usize,
    inner_meta_buf: &[u32],
    inner_vc_buf: &[u64],
    inner_global_id_base: u32,
    inner_bkt_out0: &[Num],
    inner_bkt_ranges: &[u64],
    inner_out0_hash: &[u64],
    inner_num_buckets: usize,
    inner_out0_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    traces: &[u32],
    bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    if comptime!(fast_mask != 0u64) {
        dispatch_leaf_fast(
            fast_mask,
            false,
            is_bwd,
            goal0,
            frame_out0,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            frame_len,
            0usize,
            1usize,
            0usize,
            inner_level,
            target_len,
            cache_out_dims,
            frame_dims,
            inner_base,
            inner_count,
            inner_meta_buf,
            inner_vc_buf,
            inner_global_id_base,
            inner_bkt_out0,
            inner_bkt_ranges,
            inner_out0_hash,
            inner_num_buckets,
            inner_out0_hash_mask,
            goal,
            inputs,
            traces,
            bases,
            matches,
            match_count,
        );
    }
    if comptime!(bscan_mask != 0u64) {
        let active = dispatch_flat_leaf_active(
            bscan_mask,
            false,
            is_bwd,
            goal0,
            frame_out0,
            frame_prec,
            frame_len,
            0usize,
            1usize,
            0usize,
            inner_level,
            cache_out_dims,
            frame_dims,
            goal,
            inputs,
        );
        if active != 0u32 {
            let mut j = 0usize;
            while j < inner_count {
                let inner_meta = inner_meta_buf[j];
                if !(meta_is_literal(frame_meta) && meta_is_literal(inner_meta)) {
                    let inner_vc = gpu_load_vc(inner_meta, inner_vc_buf, j);
                    let vc_res = gpu_add_var_counts(frame_vc, inner_vc, target_len);
                    if vc_res.ok && gpu_uses_required_vars(vc_res.vc) {
                        let inner_out0 = cache_out_dims[inner_base + j];
                        let inner_id = inner_global_id_base + u32::cast_from(j);
                        dispatch_flat_leaf_eval(
                            bscan_mask,
                            false,
                            is_bwd,
                            goal0,
                            active,
                            frame_out0,
                            frame_meta,
                            frame_vc,
                            frame_id,
                            frame_len,
                            0usize,
                            1usize,
                            0usize,
                            inner_out0,
                            inner_meta,
                            inner_vc,
                            inner_id,
                            inner_base,
                            inner_count,
                            j,
                            cache_out_dims,
                            frame_dims,
                            goal,
                            inputs,
                            traces,
                            bases,
                            matches,
                            match_count,
                        );
                    }
                }
                j += 1usize;
            }
        }
    }
}

#[cube]
fn fused_expand_last_frame(
    #[comptime] max_op1_fast: u64,
    #[comptime] max_op1_bscan: u64,
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    goal_is_binary: bool,
    frame_dims: &[Num],
    frame_out0: Num,
    frame_meta: u32,
    frame_vc: u64,
    frame_id: u32,
    frame_prec: u8,
    goal0: Num,
    cache_out_dims: &[Num],
    c1_base: usize,
    c1_count: usize,
    c1_meta: &[u32],
    c1_vc: &[u64],
    c1_gbase: u32,
    c1_bkt_out0: &[Num],
    c1_bkt_ranges: &[u64],
    c1_out0_hash: &[u64],
    c1_num_buckets: usize,
    c1_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    traces: &[u32],
    bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    if gpu_can_use_required_vars(frame_vc, comptime!(FUSED_PRELEAF_LVL as u32))
        && gpu_uses_required_vars(frame_vc)
    {
        dispatch_unary_leaf_item(
            false,
            true,
            goal_is_binary,
            unary_all_mask,
            unary_leaf_mask,
            goal0,
            frame_out0,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            comptime!(FUSED_LAST_FRAME_LVL as u32),
            0usize,
            cache_out_dims,
            frame_dims,
            0usize,
            1usize,
            goal,
            inputs,
            traces,
            bases,
            matches,
            match_count,
        );
    }
    // Binary leaf completions to MAX_LENGTH using cached level 1.
    let mut dir = 0u32;
    while dir < 2u32 {
        let is_bwd = dir == 1u32;
        fused_expand_leaf(
            max_op1_fast,
            max_op1_bscan,
            is_bwd,
            goal0,
            frame_out0,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            comptime!(FUSED_LAST_FRAME_LVL as u32),
            comptime!(MAX_LENGTH as u32),
            1u32,
            cache_out_dims,
            frame_dims,
            c1_base,
            c1_count,
            c1_meta,
            c1_vc,
            c1_gbase,
            c1_bkt_out0,
            c1_bkt_ranges,
            c1_out0_hash,
            c1_num_buckets,
            c1_hash_mask,
            goal,
            inputs,
            traces,
            bases,
            matches,
            match_count,
        );
        dir += 1u32;
    }
}

macro_rules! gen_fused_unary_dispatch {
    ($([$idx:expr => $_UOp:ty]),* $(,)?) => {
        #[cube]
        fn fused_unary_to_last_frame_dispatch(
            #[comptime] unary_all_mask: u64,
            #[comptime] max_op1_fast: u64,
            #[comptime] max_op1_bscan: u64,
            #[comptime] unary_leaf_mask: u64,
            goal_is_binary: bool,
            frame_dims: &[Num],
            frame_meta: u32,
            frame_vc: u64,
            _frame_id: u32,
            frame_prec: u8,
            goal0: Num,
            cache_out_dims: &[Num],
            c1_base: usize,
            c1_count: usize,
            c1_meta: &[u32],
            c1_vc: &[u64],
            c1_gbase: u32,
            c1_bkt_out0: &[Num],
            c1_bkt_ranges: &[u64],
            c1_out0_hash: &[u64],
            c1_num_buckets: usize,
            c1_hash_mask: u32,
            goal: &[Num],
            inputs: &[Num],
            traces: &mut Array<u32>,
            bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((unary_all_mask & (1u64 << ($idx))) != 0u64)
                    && frame_prec >= comptime!(UNARY_OPERATORS[$idx].prec)
                {
                    let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
                    for d in 0usize..comptime!(GOAL_LEN) {
                        out_buf[d] = gpu_unary_apply_(comptime!($idx), frame_dims[d]);
                    }
                    let op_idx = comptime!(OP_UNARY_INDEX_TABLE[$idx].raw());
                    let uprec = comptime!(UNARY_OPERATORS[$idx].prec);
                    if gpu_uses_required_vars(frame_vc)
                        && gpu_match_vec(
                            &mut out_buf,
                            goal,
                            inputs,
                            false,
                            op_idx,
                            0u32,
                            frame_meta,
                            0u64,
                            frame_vc,
                        )
                    {
                        record_frontier_match(
                            comptime!(FUSED_FIRST_FRAME_LVL as u32),
                            0u32,
                            comptime!(KIND_STEP_UNARY),
                            op_idx,
                            0u32,
                            false,
                            0u8,
                            traces.as_slice(),
                            bases,
                            matches,
                            match_count,
                        );
                    }
                    // Unary transition to the last fused frame; hash pruning is handled upstream.
                    fused_write_trace(
                        traces,
                        comptime!(FUSED_LAST_FRAME_LVL),
                        0u32,
                        0u32,
                        comptime!(KIND_STEP_UNARY),
                        op_idx,
                        comptime!(FUSED_FIRST_FRAME_LVL as u8),
                    );
                    let meta_last = pack_meta(
                        uprec,
                        op_idx,
                        false,
                        meta_ok_before_kw(frame_meta),
                        true,
                        comptime!(FUSED_LAST_FRAME_LVL as u8),
                        frame_vc,
                    );
                    let out0 = out_buf[0usize];
                    fused_expand_last_frame(
                        max_op1_fast,
                        max_op1_bscan,
                        unary_all_mask,
                        unary_leaf_mask,
                        goal_is_binary,
                        out_buf.as_slice(),
                        out0,
                        meta_last,
                        frame_vc,
                        comptime!(FRONTIER_ID_BIT),
                        uprec,
                        goal0,
                        cache_out_dims,
                        c1_base,
                        c1_count,
                        c1_meta,
                        c1_vc,
                        c1_gbase,
                        c1_bkt_out0,
                        c1_bkt_ranges,
                        c1_out0_hash,
                        c1_num_buckets,
                        c1_hash_mask,
                        goal,
                        inputs,
                        traces.as_slice(),
                        bases,
                        matches,
                        match_count,
                    );
                }
            )*
        }

        #[cube]
        fn fused_unary_entry_dispatch(
            #[comptime] unary_all_mask: u64,
            #[comptime] preleaf_fast: u64,
            #[comptime] preleaf_bscan: u64,
            #[comptime] preleaf_nonleaf: u64,
            #[comptime] max_op1_fast: u64,
            #[comptime] max_op1_bscan: u64,
            #[comptime] max_op2_fast: u64,
            #[comptime] max_op2_bscan: u64,
            #[comptime] unary_leaf_mask: u64,
            goal_is_binary: bool,
            prune_by_hash: bool,
            goal0: Num,
            _src_out0: Num,
            src_meta: u32,
            src_vc: u64,
            src_prec: u8,
            src_dims: &[Num],
            src_base: usize,
            src_stride: usize,
            parent_level: u32,
            i: usize,
            target_len: u32,
            cache_out_dims: &[Num],
            cache_lvl_info: &[u64],
            hash_bloom: &[u32],
            bloom_word_mask: u32,
            global_hash: &[u64],
            global_hash_mask: u32,
            c1_base: usize,
            c1_count: usize,
            c1_meta: &[u32],
            c1_vc: &[u64],
            c1_gbase: u32,
            c1_bkt_out0: &[Num],
            c1_bkt_ranges: &[u64],
            c1_out0_hash: &[u64],
            c1_num_buckets: usize,
            c1_hash_mask: u32,
            c2_base: usize,
            c2_count: usize,
            c2_meta: &[u32],
            c2_vc: &[u64],
            c2_gbase: u32,
            c2_bkt_out0: &[Num],
            c2_bkt_ranges: &[u64],
            c2_out0_hash: &[u64],
            c2_num_buckets: usize,
            c2_hash_mask: u32,
            goal: &[Num],
            inputs: &[Num],
            global_traces: &[u32],
            global_bases: &[u32],
            traces: &mut Array<u32>,
            bases: &[u32],
            matches: &mut [u32],
            match_count: &[Atomic<u32>],
        ) {
            $(
                if comptime!((unary_all_mask & (1u64 << ($idx))) != 0u64)
                    && src_prec >= comptime!(UNARY_OPERATORS[$idx].prec)
                {
                    let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
                    for d in 0usize..comptime!(GOAL_LEN) {
                        let v = load_outer_dim(
                            false,
                            cache_out_dims,
                            src_dims,
                            src_base,
                            src_stride,
                            i,
                            d,
                        );
                        out_buf[d] = gpu_unary_apply_(comptime!($idx), v);
                    }
                    let op_idx = comptime!(OP_UNARY_INDEX_TABLE[$idx].raw());
                    let uprec = comptime!(UNARY_OPERATORS[$idx].prec);
                    if gpu_uses_required_vars(src_vc)
                        && gpu_match_vec(
                            &mut out_buf,
                            goal,
                            inputs,
                            false,
                            op_idx,
                            0u32,
                            src_meta,
                            0u64,
                            src_vc,
                        )
                    {
                        record_frontier_match(
                            parent_level,
                            u32::cast_from(i),
                            comptime!(KIND_STEP_UNARY),
                            op_idx,
                            0u32,
                            false,
                            0u8,
                            global_traces,
                            global_bases,
                            matches,
                            match_count,
                        );
                    }
                    let mut skip = false;
                    if prune_by_hash {
                        skip = is_pruned_by_global_hash(
                            &mut out_buf,
                            uprec,
                            hash_bloom,
                            bloom_word_mask,
                            global_hash,
                            global_hash_mask,
                            cache_out_dims,
                            cache_lvl_info,
                        );
                    }
                    if !skip {
                        fused_write_trace(
                            traces,
                            target_len as usize,
                            0u32,
                            0u32,
                            comptime!(KIND_STEP_UNARY),
                            op_idx,
                            u8::cast_from(parent_level),
                        );
                        let meta_t = pack_meta(
                            uprec,
                            op_idx,
                            false,
                            meta_ok_before_kw(src_meta),
                            true,
                            u8::cast_from(target_len),
                            src_vc,
                        );
                        let out0 = out_buf[0usize];
                        if comptime!(FUSED_HAS_FIRST_FRAME) && target_len == comptime!(FUSED_FIRST_FRAME_LVL as u32) {
                            fused_expand_first_frame(
                                preleaf_fast,
                                preleaf_bscan,
                                preleaf_nonleaf,
                                max_op1_fast,
                                max_op1_bscan,
                                max_op2_fast,
                                max_op2_bscan,
                                unary_all_mask,
                                unary_leaf_mask,
                                goal_is_binary,
                                out_buf.as_slice(),
                                out0,
                                meta_t,
                                src_vc,
                                comptime!(FRONTIER_ID_BIT),
                                uprec,
                                goal0,
                                cache_out_dims,
                                c1_base,
                                c1_count,
                                c1_meta,
                                c1_vc,
                                c1_gbase,
                                c1_bkt_out0,
                                c1_bkt_ranges,
                                c1_out0_hash,
                                c1_num_buckets,
                                c1_hash_mask,
                                c2_base,
                                c2_count,
                                c2_meta,
                                c2_vc,
                                c2_gbase,
                                c2_bkt_out0,
                                c2_bkt_ranges,
                                c2_out0_hash,
                                c2_num_buckets,
                                c2_hash_mask,
                                goal,
                                inputs,
                                traces,
                                bases,
                                matches,
                                match_count,
                            );
                        } else {
                            fused_expand_last_frame(
                                max_op1_fast,
                                max_op1_bscan,
                                unary_all_mask,
                                unary_leaf_mask,
                                goal_is_binary,
                                out_buf.as_slice(),
                                out0,
                                meta_t,
                                src_vc,
                                comptime!(FRONTIER_ID_BIT),
                                uprec,
                                goal0,
                                cache_out_dims,
                                c1_base,
                                c1_count,
                                c1_meta,
                                c1_vc,
                                c1_gbase,
                                c1_bkt_out0,
                                c1_bkt_ranges,
                                c1_out0_hash,
                                c1_num_buckets,
                                c1_hash_mask,
                                goal,
                                inputs,
                                traces.as_slice(),
                                bases,
                                matches,
                                match_count,
                            );
                        }
                    }
                }
            )*
        }
    };
}

crate::params::for_each_unary_op!(gen_fused_unary_dispatch);

#[cube]
fn fused_expand_first_frame(
    #[comptime] preleaf_fast: u64,
    #[comptime] preleaf_bscan: u64,
    #[comptime] preleaf_nonleaf: u64,
    #[comptime] max_op1_fast: u64,
    #[comptime] max_op1_bscan: u64,
    #[comptime] max_op2_fast: u64,
    #[comptime] max_op2_bscan: u64,
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    goal_is_binary: bool,
    frame_dims: &[Num],
    frame_out0: Num,
    frame_meta: u32,
    frame_vc: u64,
    frame_id: u32,
    frame_prec: u8,
    goal0: Num,
    cache_out_dims: &[Num],
    c1_base: usize,
    c1_count: usize,
    c1_meta: &[u32],
    c1_vc: &[u64],
    c1_gbase: u32,
    c1_bkt_out0: &[Num],
    c1_bkt_ranges: &[u64],
    c1_out0_hash: &[u64],
    c1_num_buckets: usize,
    c1_hash_mask: u32,
    c2_base: usize,
    c2_count: usize,
    c2_meta: &[u32],
    c2_vc: &[u64],
    c2_gbase: u32,
    c2_bkt_out0: &[Num],
    c2_bkt_ranges: &[u64],
    c2_out0_hash: &[u64],
    c2_num_buckets: usize,
    c2_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    traces: &mut Array<u32>,
    bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    // Binary target FUSED_PRELEAF_LVL, op_len 1: leaf ops.
    let mut dir = 0u32;
    while dir < 2u32 {
        let is_bwd = dir == 1u32;
        fused_expand_leaf(
            preleaf_fast,
            preleaf_bscan,
            is_bwd,
            goal0,
            frame_out0,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            comptime!(FUSED_FIRST_FRAME_LVL as u32),
            comptime!(FUSED_PRELEAF_LVL as u32),
            1u32,
            cache_out_dims,
            frame_dims,
            c1_base,
            c1_count,
            c1_meta,
            c1_vc,
            c1_gbase,
            c1_bkt_out0,
            c1_bkt_ranges,
            c1_out0_hash,
            c1_num_buckets,
            c1_hash_mask,
            goal,
            inputs,
            traces.as_slice(),
            bases,
            matches,
            match_count,
        );
        dir += 1u32;
    }

    // Binary target FUSED_PRELEAF_LVL, op_len 1: nonleaf preleaf ops
    // followed by a trailing unary to MAX_LENGTH.
    if comptime!(preleaf_nonleaf != 0u64) {
        let mut dir = 0u32;
        while dir < 2u32 {
            let is_bwd = dir == 1u32;
            let mut j = 0usize;
            while j < c1_count {
                let r_meta = c1_meta[j];
                if !(meta_is_literal(frame_meta) && meta_is_literal(r_meta)) {
                    let r_vc = gpu_load_vc(r_meta, c1_vc, j);
                    let vc_res =
                        gpu_add_var_counts(frame_vc, r_vc, comptime!(FUSED_PRELEAF_LVL as u32));
                    if vc_res.ok && gpu_uses_required_vars(vc_res.vc) {
                        let r_id = c1_gbase + u32::cast_from(j);
                        let r0 = cache_out_dims[c1_base + j];
                        dispatch_preleaf_unary_bin(
                            preleaf_nonleaf,
                            false,
                            is_bwd,
                            goal_is_binary,
                            unary_leaf_mask,
                            goal0,
                            frame_meta,
                            frame_vc,
                            frame_id,
                            frame_out0,
                            r_meta,
                            r_vc,
                            r_id,
                            r0,
                            comptime!(FUSED_FIRST_FRAME_LVL as u32),
                            0usize,
                            1usize,
                            0usize,
                            c1_base,
                            c1_count,
                            j,
                            comptime!(FUSED_PRELEAF_LVL as u32),
                            cache_out_dims,
                            frame_dims,
                            goal,
                            inputs,
                            traces.as_slice(),
                            bases,
                            matches,
                            match_count,
                        );
                    }
                }
                j += 1usize;
            }
            dir += 1u32;
        }
    }

    // Binary target MAX_LENGTH, op_len 1, inner cached level 2.
    let mut dir = 0u32;
    while dir < 2u32 {
        let is_bwd = dir == 1u32;
        fused_expand_leaf(
            max_op1_fast,
            max_op1_bscan,
            is_bwd,
            goal0,
            frame_out0,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            comptime!(FUSED_FIRST_FRAME_LVL as u32),
            comptime!(MAX_LENGTH as u32),
            2u32,
            cache_out_dims,
            frame_dims,
            c2_base,
            c2_count,
            c2_meta,
            c2_vc,
            c2_gbase,
            c2_bkt_out0,
            c2_bkt_ranges,
            c2_out0_hash,
            c2_num_buckets,
            c2_hash_mask,
            goal,
            inputs,
            traces.as_slice(),
            bases,
            matches,
            match_count,
        );
        dir += 1u32;
    }

    // Binary target MAX_LENGTH, op_len 2, inner cached level 1.
    let mut dir = 0u32;
    while dir < 2u32 {
        let is_bwd = dir == 1u32;
        fused_expand_leaf(
            max_op2_fast,
            max_op2_bscan,
            is_bwd,
            goal0,
            frame_out0,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            comptime!(FUSED_FIRST_FRAME_LVL as u32),
            comptime!(MAX_LENGTH as u32),
            1u32,
            cache_out_dims,
            frame_dims,
            c1_base,
            c1_count,
            c1_meta,
            c1_vc,
            c1_gbase,
            c1_bkt_out0,
            c1_bkt_ranges,
            c1_out0_hash,
            c1_num_buckets,
            c1_hash_mask,
            goal,
            inputs,
            traces.as_slice(),
            bases,
            matches,
            match_count,
        );
        dir += 1u32;
    }

    // Unary target FUSED_LAST_FRAME_LVL -> local frame and tail expansion.
    if gpu_can_use_required_vars(frame_vc, comptime!(FUSED_LAST_FRAME_LVL as u32)) {
        fused_unary_to_last_frame_dispatch(
            unary_all_mask,
            max_op1_fast,
            max_op1_bscan,
            unary_leaf_mask,
            goal_is_binary,
            frame_dims,
            frame_meta,
            frame_vc,
            frame_id,
            frame_prec,
            goal0,
            cache_out_dims,
            c1_base,
            c1_count,
            c1_meta,
            c1_vc,
            c1_gbase,
            c1_bkt_out0,
            c1_bkt_ranges,
            c1_out0_hash,
            c1_num_buckets,
            c1_hash_mask,
            goal,
            inputs,
            traces,
            bases,
            matches,
            match_count,
        );
    }

    // Parens target FUSED_PRELEAF_LVL: direct parens match at the preleaf
    // level plus trailing unary completions at MAX_LENGTH.
    let p_op = comptime!(OP_INDEX_PARENS.raw());
    if gpu_can_use_required_vars(frame_vc, comptime!(FUSED_PRELEAF_LVL as u32))
        && meta_op_idx(frame_meta) < p_op
        && gpu_uses_required_vars(frame_vc)
    {
        if check_unary_or_parens_leaf_match(
            false,
            0usize,
            0usize,
            0usize,
            goal0,
            frame_out0,
            0usize,
            cache_out_dims,
            frame_dims,
            0usize,
            1usize,
            goal,
            inputs,
            p_op,
            frame_meta,
            frame_vc,
        ) {
            record_frontier_match(
                comptime!(FUSED_FIRST_FRAME_LVL as u32),
                0u32,
                comptime!(KIND_STEP_PARENS),
                p_op,
                0u32,
                false,
                0u8,
                traces.as_slice(),
                bases,
                matches,
                match_count,
            );
        }
        dispatch_parens_unary_leaf(
            unary_leaf_mask,
            false,
            p_op,
            goal_is_binary,
            goal0,
            frame_out0,
            frame_vc,
            frame_id,
            comptime!(FUSED_FIRST_FRAME_LVL as u32),
            0usize,
            comptime!(FUSED_PRELEAF_LVL as u32),
            cache_out_dims,
            frame_dims,
            0usize,
            1usize,
            goal,
            inputs,
            traces.as_slice(),
            bases,
            matches,
            match_count,
        );
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_fused_bin_nonroot(
    #[comptime] op_mask: u64,
    #[comptime] preleaf_fast: u64,
    #[comptime] preleaf_bscan: u64,
    #[comptime] preleaf_nonleaf: u64,
    #[comptime] max_op1_fast: u64,
    #[comptime] max_op1_bscan: u64,
    #[comptime] max_op2_fast: u64,
    #[comptime] max_op2_bscan: u64,
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    l_dims: &[Num],
    l_meta_buf: &[u32],
    l_vc_buf: &[u64],
    parent_level: u32,
    l_base: usize,
    l_stride: usize,
    l_count: usize,
    r_meta_buf: &[u32],
    r_vc_buf: &[u64],
    r_global_id_base: u32,
    r_base: usize,
    r_count: usize,
    target_len: u32,
    c1_base: usize,
    c1_count: usize,
    c1_meta: &[u32],
    c1_vc: &[u64],
    c1_gbase: u32,
    c1_bkt_out0: &[Num],
    c1_bkt_ranges: &[u64],
    c1_out0_hash: &[u64],
    c1_num_buckets: usize,
    c1_hash_mask: u32,
    c2_base: usize,
    c2_count: usize,
    c2_meta: &[u32],
    c2_vc: &[u64],
    c2_gbase: u32,
    c2_bkt_out0: &[Num],
    c2_bkt_ranges: &[u64],
    c2_out0_hash: &[u64],
    c2_num_buckets: usize,
    c2_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    local_trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let prune_by_hash = (flags & comptime!(FLAG_PRUNE_BY_HASH)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;
    let goal0 = goal[0usize];

    let mut i = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while i < l_count {
        let l_meta = l_meta_buf[i];
        let l_vc = gpu_load_vc(l_meta, l_vc_buf, i);
        let l_id = load_src_id(false, 0u32, i);

        let mut traces = Array::<u32>::new(comptime!(LOCAL_TRACE_WORDS));
        fused_copy_parent_trace(parent_level, i, frontier_traces, trace_bases, &mut traces);

        let mut j = 0usize;
        while j < r_count {
            let r_meta = r_meta_buf[j];
            if !(meta_is_literal(l_meta) && meta_is_literal(r_meta)) {
                let r_vc = gpu_load_vc(r_meta, r_vc_buf, j);
                let vc_res = gpu_add_var_counts(l_vc, r_vc, target_len);
                if vc_res.ok {
                    let req_vars = gpu_uses_required_vars(vc_res.vc);
                    let r_id = r_global_id_base + u32::cast_from(j);
                    let fwd_mask =
                        dispatch_nonleaf_mask(op_mask, false, l_meta, l_id, r_meta, r_id);
                    let bwd_mask = dispatch_nonleaf_mask(op_mask, true, l_meta, l_id, r_meta, r_id);

                    let mut dir = 0u32;
                    while dir < 2u32 {
                        let is_bwd = dir == 1u32;
                        let mut rem = if is_bwd { bwd_mask } else { fwd_mask };
                        while rem != 0u32 {
                            let bit = 1u32 << rem.trailing_zeros();
                            rem ^= bit;
                            let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
                            let eval = dispatch_nonleaf_eval_one(
                                op_mask,
                                false,
                                is_bwd,
                                bit,
                                cache_out_dims,
                                l_dims,
                                l_base,
                                l_stride,
                                i,
                                r_base,
                                r_count,
                                j,
                                &mut out_buf,
                            );
                            if eval.ok {
                                if req_vars {
                                    let el_meta = if is_bwd { r_meta } else { l_meta };
                                    let er_meta = if is_bwd { l_meta } else { r_meta };
                                    let el_vc = if is_bwd { r_vc } else { l_vc };
                                    let er_vc = if is_bwd { l_vc } else { r_vc };
                                    if gpu_match_vec(
                                        &mut out_buf,
                                        goal,
                                        inputs,
                                        true,
                                        eval.op_idx,
                                        el_meta,
                                        er_meta,
                                        el_vc,
                                        er_vc,
                                    ) {
                                        let sk = if is_bwd {
                                            comptime!(KIND_STEP_BIN_L)
                                        } else {
                                            comptime!(KIND_STEP_BIN_R)
                                        };
                                        record_frontier_match(
                                            parent_level,
                                            u32::cast_from(i),
                                            sk,
                                            eval.op_idx,
                                            r_id,
                                            false,
                                            0u8,
                                            frontier_traces,
                                            trace_bases,
                                            matches,
                                            match_count,
                                        );
                                    }
                                }
                                let ok_bef = if is_bwd {
                                    meta_ok_before_kw(l_meta)
                                } else {
                                    meta_ok_before_kw(r_meta)
                                };
                                let ok_aft = if is_bwd {
                                    meta_ok_after_kw(r_meta)
                                } else {
                                    meta_ok_after_kw(l_meta)
                                };
                                let mut skip = false;
                                if prune_by_hash {
                                    skip = is_pruned_by_global_hash(
                                        &mut out_buf,
                                        eval.prec,
                                        hash_bloom,
                                        bloom_word_mask,
                                        global_hash,
                                        global_hash_mask,
                                        cache_out_dims,
                                        cache_lvl_info,
                                    );
                                }
                                if !skip {
                                    let tr_l = if is_bwd { r_id } else { 0u32 };
                                    let tr_r = if is_bwd { 0u32 } else { r_id };
                                    let tr_k = if is_bwd {
                                        comptime!(KIND_STEP_BIN_L)
                                    } else {
                                        comptime!(KIND_STEP_BIN_R)
                                    };
                                    fused_write_trace(
                                        &mut traces,
                                        target_len as usize,
                                        tr_l,
                                        tr_r,
                                        tr_k,
                                        eval.op_idx,
                                        u8::cast_from(parent_level),
                                    );
                                    let meta_t = pack_meta(
                                        eval.prec,
                                        eval.op_idx,
                                        false,
                                        ok_bef,
                                        ok_aft,
                                        u8::cast_from(target_len),
                                        vc_res.vc,
                                    );
                                    let out0 = out_buf[0usize];
                                    if comptime!(FUSED_HAS_FIRST_FRAME)
                                        && target_len == comptime!(FUSED_FIRST_FRAME_LVL as u32)
                                    {
                                        fused_expand_first_frame(
                                            preleaf_fast,
                                            preleaf_bscan,
                                            preleaf_nonleaf,
                                            max_op1_fast,
                                            max_op1_bscan,
                                            max_op2_fast,
                                            max_op2_bscan,
                                            unary_all_mask,
                                            unary_leaf_mask,
                                            goal_is_binary,
                                            out_buf.as_slice(),
                                            out0,
                                            meta_t,
                                            vc_res.vc,
                                            comptime!(FRONTIER_ID_BIT),
                                            eval.prec,
                                            goal0,
                                            cache_out_dims,
                                            c1_base,
                                            c1_count,
                                            c1_meta,
                                            c1_vc,
                                            c1_gbase,
                                            c1_bkt_out0,
                                            c1_bkt_ranges,
                                            c1_out0_hash,
                                            c1_num_buckets,
                                            c1_hash_mask,
                                            c2_base,
                                            c2_count,
                                            c2_meta,
                                            c2_vc,
                                            c2_gbase,
                                            c2_bkt_out0,
                                            c2_bkt_ranges,
                                            c2_out0_hash,
                                            c2_num_buckets,
                                            c2_hash_mask,
                                            goal,
                                            inputs,
                                            &mut traces,
                                            local_trace_bases,
                                            matches,
                                            match_count,
                                        );
                                    } else {
                                        fused_expand_last_frame(
                                            max_op1_fast,
                                            max_op1_bscan,
                                            unary_all_mask,
                                            unary_leaf_mask,
                                            goal_is_binary,
                                            out_buf.as_slice(),
                                            out0,
                                            meta_t,
                                            vc_res.vc,
                                            comptime!(FRONTIER_ID_BIT),
                                            eval.prec,
                                            goal0,
                                            cache_out_dims,
                                            c1_base,
                                            c1_count,
                                            c1_meta,
                                            c1_vc,
                                            c1_gbase,
                                            c1_bkt_out0,
                                            c1_bkt_ranges,
                                            c1_out0_hash,
                                            c1_num_buckets,
                                            c1_hash_mask,
                                            goal,
                                            inputs,
                                            traces.as_slice(),
                                            local_trace_bases,
                                            matches,
                                            match_count,
                                        );
                                    }
                                }
                            }
                        }
                        dir += 1u32;
                    }
                }
            }
            j += 1usize;
        }
        i += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_fused_bin_root(
    #[comptime] op_mask: u64,
    #[comptime] preleaf_fast: u64,
    #[comptime] preleaf_bscan: u64,
    #[comptime] preleaf_nonleaf: u64,
    #[comptime] max_op1_fast: u64,
    #[comptime] max_op1_bscan: u64,
    #[comptime] max_op2_fast: u64,
    #[comptime] max_op2_bscan: u64,
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    l_meta_buf: &[u32],
    l_vc_buf: &[u64],
    l_base: usize,
    l_count: usize,
    l_gbase: u32,
    r_meta_buf: &[u32],
    r_vc_buf: &[u64],
    r_base: usize,
    r_count: usize,
    r_gbase: u32,
    target_len: u32,
    c1_base: usize,
    c1_count: usize,
    c1_meta: &[u32],
    c1_vc: &[u64],
    c1_gbase: u32,
    c1_bkt_out0: &[Num],
    c1_bkt_ranges: &[u64],
    c1_out0_hash: &[u64],
    c1_num_buckets: usize,
    c1_hash_mask: u32,
    c2_base: usize,
    c2_count: usize,
    c2_meta: &[u32],
    c2_vc: &[u64],
    c2_gbase: u32,
    c2_bkt_out0: &[Num],
    c2_bkt_ranges: &[u64],
    c2_out0_hash: &[u64],
    c2_num_buckets: usize,
    c2_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    local_trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let prune_by_hash = (flags & comptime!(FLAG_PRUNE_BY_HASH)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;
    let goal0 = goal[0usize];
    let total = l_count * r_count;

    let mut tid = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while tid < total {
        let i = tid / r_count;
        let j = tid % r_count;
        let l_meta = l_meta_buf[i];
        let l_vc = gpu_load_vc(l_meta, l_vc_buf, i);
        let r_meta = r_meta_buf[j];
        if !(meta_is_literal(l_meta) && meta_is_literal(r_meta)) {
            let r_vc = gpu_load_vc(r_meta, r_vc_buf, j);
            let vc_res = gpu_add_var_counts(l_vc, r_vc, target_len);
            if vc_res.ok {
                let req_vars = gpu_uses_required_vars(vc_res.vc);
                let l_id = l_gbase + u32::cast_from(i);
                let r_id = r_gbase + u32::cast_from(j);
                let mut fwd_mask =
                    dispatch_nonleaf_mask(op_mask, false, l_meta, l_id, r_meta, r_id);

                let mut traces = Array::<u32>::new(comptime!(LOCAL_TRACE_WORDS));
                while fwd_mask != 0u32 {
                    let bit = 1u32 << fwd_mask.trailing_zeros();
                    fwd_mask ^= bit;
                    let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
                    let eval = dispatch_nonleaf_eval_one(
                        op_mask,
                        true,
                        false,
                        bit,
                        cache_out_dims,
                        cache_out_dims,
                        l_base,
                        l_count,
                        i,
                        r_base,
                        r_count,
                        j,
                        &mut out_buf,
                    );
                    if eval.ok {
                        if req_vars
                            && gpu_match_vec(
                                &mut out_buf,
                                goal,
                                inputs,
                                true,
                                eval.op_idx,
                                l_meta,
                                r_meta,
                                l_vc,
                                r_vc,
                            )
                        {
                            record_root_match(
                                comptime!(KIND_ROOT_BIN),
                                eval.op_idx,
                                l_id,
                                r_id,
                                false,
                                0u8,
                                matches,
                                match_count,
                            );
                        }
                        let ok_bef = meta_ok_before_kw(r_meta);
                        let ok_aft = meta_ok_after_kw(l_meta);
                        let mut skip = false;
                        if prune_by_hash {
                            skip = is_pruned_by_global_hash(
                                &mut out_buf,
                                eval.prec,
                                hash_bloom,
                                bloom_word_mask,
                                global_hash,
                                global_hash_mask,
                                cache_out_dims,
                                cache_lvl_info,
                            );
                        }
                        if !skip {
                            fused_write_trace(
                                &mut traces,
                                target_len as usize,
                                l_id,
                                r_id,
                                comptime!(KIND_ROOT_BIN),
                                eval.op_idx,
                                0u8,
                            );
                            let meta_t = pack_meta(
                                eval.prec,
                                eval.op_idx,
                                false,
                                ok_bef,
                                ok_aft,
                                u8::cast_from(target_len),
                                vc_res.vc,
                            );
                            let out0 = out_buf[0usize];
                            if comptime!(FUSED_HAS_FIRST_FRAME)
                                && target_len == comptime!(FUSED_FIRST_FRAME_LVL as u32)
                            {
                                fused_expand_first_frame(
                                    preleaf_fast,
                                    preleaf_bscan,
                                    preleaf_nonleaf,
                                    max_op1_fast,
                                    max_op1_bscan,
                                    max_op2_fast,
                                    max_op2_bscan,
                                    unary_all_mask,
                                    unary_leaf_mask,
                                    goal_is_binary,
                                    out_buf.as_slice(),
                                    out0,
                                    meta_t,
                                    vc_res.vc,
                                    comptime!(FRONTIER_ID_BIT),
                                    eval.prec,
                                    goal0,
                                    cache_out_dims,
                                    c1_base,
                                    c1_count,
                                    c1_meta,
                                    c1_vc,
                                    c1_gbase,
                                    c1_bkt_out0,
                                    c1_bkt_ranges,
                                    c1_out0_hash,
                                    c1_num_buckets,
                                    c1_hash_mask,
                                    c2_base,
                                    c2_count,
                                    c2_meta,
                                    c2_vc,
                                    c2_gbase,
                                    c2_bkt_out0,
                                    c2_bkt_ranges,
                                    c2_out0_hash,
                                    c2_num_buckets,
                                    c2_hash_mask,
                                    goal,
                                    inputs,
                                    &mut traces,
                                    local_trace_bases,
                                    matches,
                                    match_count,
                                );
                            } else {
                                fused_expand_last_frame(
                                    max_op1_fast,
                                    max_op1_bscan,
                                    unary_all_mask,
                                    unary_leaf_mask,
                                    goal_is_binary,
                                    out_buf.as_slice(),
                                    out0,
                                    meta_t,
                                    vc_res.vc,
                                    comptime!(FRONTIER_ID_BIT),
                                    eval.prec,
                                    goal0,
                                    cache_out_dims,
                                    c1_base,
                                    c1_count,
                                    c1_meta,
                                    c1_vc,
                                    c1_gbase,
                                    c1_bkt_out0,
                                    c1_bkt_ranges,
                                    c1_out0_hash,
                                    c1_num_buckets,
                                    c1_hash_mask,
                                    goal,
                                    inputs,
                                    traces.as_slice(),
                                    local_trace_bases,
                                    matches,
                                    match_count,
                                );
                            }
                        }
                    }
                }
            }
        }
        tid += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_fused_unary(
    #[comptime] unary_all_mask: u64,
    #[comptime] preleaf_fast: u64,
    #[comptime] preleaf_bscan: u64,
    #[comptime] preleaf_nonleaf: u64,
    #[comptime] max_op1_fast: u64,
    #[comptime] max_op1_bscan: u64,
    #[comptime] max_op2_fast: u64,
    #[comptime] max_op2_bscan: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    src_dims: &[Num],
    src_meta_buf: &[u32],
    src_vc_buf: &[u64],
    parent_level: u32,
    src_base: usize,
    src_stride: usize,
    src_count: usize,
    target_len: u32,
    c1_base: usize,
    c1_count: usize,
    c1_meta: &[u32],
    c1_vc: &[u64],
    c1_gbase: u32,
    c1_bkt_out0: &[Num],
    c1_bkt_ranges: &[u64],
    c1_out0_hash: &[u64],
    c1_num_buckets: usize,
    c1_hash_mask: u32,
    c2_base: usize,
    c2_count: usize,
    c2_meta: &[u32],
    c2_vc: &[u64],
    c2_gbase: u32,
    c2_bkt_out0: &[Num],
    c2_bkt_ranges: &[u64],
    c2_out0_hash: &[u64],
    c2_num_buckets: usize,
    c2_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    local_trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let prune_by_hash = (flags & comptime!(FLAG_PRUNE_BY_HASH)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;

    let mut i = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while i < src_count {
        let src_meta = src_meta_buf[i];
        let src_vc = gpu_load_vc(src_meta, src_vc_buf, i);
        if gpu_can_use_required_vars(src_vc, target_len) {
            let src_out0 = load_src_out0(false, cache_out_dims, src_dims, src_base, i);
            let src_prec = meta_prec(src_meta);
            let mut traces = Array::<u32>::new(comptime!(LOCAL_TRACE_WORDS));
            fused_copy_parent_trace(parent_level, i, frontier_traces, trace_bases, &mut traces);
            fused_unary_entry_dispatch(
                unary_all_mask,
                preleaf_fast,
                preleaf_bscan,
                preleaf_nonleaf,
                max_op1_fast,
                max_op1_bscan,
                max_op2_fast,
                max_op2_bscan,
                unary_leaf_mask,
                goal_is_binary,
                prune_by_hash,
                goal[0usize],
                src_out0,
                src_meta,
                src_vc,
                src_prec,
                src_dims,
                src_base,
                src_stride,
                parent_level,
                i,
                target_len,
                cache_out_dims,
                cache_lvl_info,
                hash_bloom,
                bloom_word_mask,
                global_hash,
                global_hash_mask,
                c1_base,
                c1_count,
                c1_meta,
                c1_vc,
                c1_gbase,
                c1_bkt_out0,
                c1_bkt_ranges,
                c1_out0_hash,
                c1_num_buckets,
                c1_hash_mask,
                c2_base,
                c2_count,
                c2_meta,
                c2_vc,
                c2_gbase,
                c2_bkt_out0,
                c2_bkt_ranges,
                c2_out0_hash,
                c2_num_buckets,
                c2_hash_mask,
                goal,
                inputs,
                frontier_traces,
                trace_bases,
                &mut traces,
                local_trace_bases,
                matches,
                match_count,
            );
        }
        i += grid_stride;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_fused_parens(
    #[comptime] preleaf_fast: u64,
    #[comptime] preleaf_bscan: u64,
    #[comptime] preleaf_nonleaf: u64,
    #[comptime] max_op1_fast: u64,
    #[comptime] max_op1_bscan: u64,
    #[comptime] max_op2_fast: u64,
    #[comptime] max_op2_bscan: u64,
    #[comptime] unary_all_mask: u64,
    #[comptime] unary_leaf_mask: u64,
    flags: u32,
    cache_out_dims: &[Num],
    cache_lvl_info: &[u64],
    hash_bloom: &[u32],
    bloom_word_mask: u32,
    global_hash: &[u64],
    global_hash_mask: u32,
    src_dims: &[Num],
    src_meta_buf: &[u32],
    src_vc_buf: &[u64],
    parent_level: u32,
    src_base: usize,
    src_stride: usize,
    src_count: usize,
    target_len: u32,
    c1_base: usize,
    c1_count: usize,
    c1_meta: &[u32],
    c1_vc: &[u64],
    c1_gbase: u32,
    c1_bkt_out0: &[Num],
    c1_bkt_ranges: &[u64],
    c1_out0_hash: &[u64],
    c1_num_buckets: usize,
    c1_hash_mask: u32,
    c2_base: usize,
    c2_count: usize,
    c2_meta: &[u32],
    c2_vc: &[u64],
    c2_gbase: u32,
    c2_bkt_out0: &[Num],
    c2_bkt_ranges: &[u64],
    c2_out0_hash: &[u64],
    c2_num_buckets: usize,
    c2_hash_mask: u32,
    goal: &[Num],
    inputs: &[Num],
    frontier_traces: &[u32],
    trace_bases: &[u32],
    local_trace_bases: &[u32],
    matches: &mut [u32],
    match_count: &[Atomic<u32>],
) {
    let prune_by_hash = (flags & comptime!(FLAG_PRUNE_BY_HASH)) != 0u32;
    let goal_is_binary = (flags & comptime!(FLAG_GOAL_IS_BINARY)) != 0u32;
    let goal0 = goal[0usize];
    let p_op = comptime!(OP_INDEX_PARENS.raw());
    let p_prec = comptime!(OP_INDEX_PARENS.prec());

    let mut i = (CUBE_POS_X * CUBE_DIM_X + UNIT_POS_X) as usize;
    let grid_stride = (CUBE_COUNT_X * CUBE_DIM_X) as usize;

    while i < src_count {
        let src_meta = src_meta_buf[i];
        let src_vc = gpu_load_vc(src_meta, src_vc_buf, i);
        if gpu_can_use_required_vars(src_vc, target_len) && meta_op_idx(src_meta) < p_op {
            let mut traces = Array::<u32>::new(comptime!(LOCAL_TRACE_WORDS));
            fused_copy_parent_trace(parent_level, i, frontier_traces, trace_bases, &mut traces);
            let mut out_buf = Array::<Num>::new(comptime!(GOAL_LEN));
            for d in 0usize..comptime!(GOAL_LEN) {
                out_buf[d] =
                    load_outer_dim(false, cache_out_dims, src_dims, src_base, src_stride, i, d);
            }
            if gpu_uses_required_vars(src_vc)
                && gpu_match_vec(
                    &mut out_buf,
                    goal,
                    inputs,
                    false,
                    p_op,
                    0u32,
                    src_meta,
                    0u64,
                    src_vc,
                )
            {
                record_frontier_match(
                    parent_level,
                    u32::cast_from(i),
                    comptime!(KIND_STEP_PARENS),
                    p_op,
                    0u32,
                    false,
                    0u8,
                    frontier_traces,
                    trace_bases,
                    matches,
                    match_count,
                );
            }
            let mut skip = false;
            if prune_by_hash {
                skip = is_pruned_by_global_hash(
                    &mut out_buf,
                    p_prec,
                    hash_bloom,
                    bloom_word_mask,
                    global_hash,
                    global_hash_mask,
                    cache_out_dims,
                    cache_lvl_info,
                );
            }
            if !skip {
                fused_write_trace(
                    &mut traces,
                    target_len as usize,
                    0u32,
                    0u32,
                    comptime!(KIND_STEP_PARENS),
                    p_op,
                    u8::cast_from(parent_level),
                );
                let meta_t = pack_meta(
                    p_prec,
                    p_op,
                    false,
                    true,
                    true,
                    u8::cast_from(target_len),
                    src_vc,
                );
                let out0 = out_buf[0usize];
                if comptime!(FUSED_HAS_FIRST_FRAME)
                    && target_len == comptime!(FUSED_FIRST_FRAME_LVL as u32)
                {
                    fused_expand_first_frame(
                        preleaf_fast,
                        preleaf_bscan,
                        preleaf_nonleaf,
                        max_op1_fast,
                        max_op1_bscan,
                        max_op2_fast,
                        max_op2_bscan,
                        unary_all_mask,
                        unary_leaf_mask,
                        goal_is_binary,
                        out_buf.as_slice(),
                        out0,
                        meta_t,
                        src_vc,
                        comptime!(FRONTIER_ID_BIT),
                        p_prec,
                        goal0,
                        cache_out_dims,
                        c1_base,
                        c1_count,
                        c1_meta,
                        c1_vc,
                        c1_gbase,
                        c1_bkt_out0,
                        c1_bkt_ranges,
                        c1_out0_hash,
                        c1_num_buckets,
                        c1_hash_mask,
                        c2_base,
                        c2_count,
                        c2_meta,
                        c2_vc,
                        c2_gbase,
                        c2_bkt_out0,
                        c2_bkt_ranges,
                        c2_out0_hash,
                        c2_num_buckets,
                        c2_hash_mask,
                        goal,
                        inputs,
                        &mut traces,
                        local_trace_bases,
                        matches,
                        match_count,
                    );
                } else {
                    fused_expand_last_frame(
                        max_op1_fast,
                        max_op1_bscan,
                        unary_all_mask,
                        unary_leaf_mask,
                        goal_is_binary,
                        out_buf.as_slice(),
                        out0,
                        meta_t,
                        src_vc,
                        comptime!(FRONTIER_ID_BIT),
                        p_prec,
                        goal0,
                        cache_out_dims,
                        c1_base,
                        c1_count,
                        c1_meta,
                        c1_vc,
                        c1_gbase,
                        c1_bkt_out0,
                        c1_bkt_ranges,
                        c1_out0_hash,
                        c1_num_buckets,
                        c1_hash_mask,
                        goal,
                        inputs,
                        traces.as_slice(),
                        local_trace_bases,
                        matches,
                        match_count,
                    );
                }
            }
        }
        i += grid_stride;
    }
}
