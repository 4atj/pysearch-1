use cubecl::prelude::*;
use cubecl::server::Handle;

use super::{kernels::*, ops::*, GpuSearchContext, MAX_GRID_X};
use crate::params::{Num, MAX_LENGTH};

const MAX_PAIRS_PER_BATCH: u64 = 67_108_864;
const MIN_ASYNC_PAIRS: u64 = 1_024;
const DIRECT_SAFE_PAIR_MIN: u64 = 16_384;
const MASK_CHUNK_BITS: u32 = 16;
const BSCAN_MIN_GRID_X: u64 = 256;
const BSCAN_MAX_GRID_Y: usize = 256;
const BATCH_SCALE_FIT: f64 = 0.90;
const BATCH_SCALE_SHRINK: f64 = 0.85;

#[inline]
fn next_mask_chunk(rem: &mut u64, max_bits: u32) -> u64 {
    let mut chunk = 0u64;
    let mut count = 0u32;
    while *rem != 0 && count < max_bits {
        let bit = *rem & rem.wrapping_neg();
        chunk |= bit;
        *rem ^= bit;
        count += 1;
    }
    chunk
}

impl GpuSearchContext {
    pub(super) fn launch_bin_leaf(
        &self,
        is_root: bool,
        swap_oi: bool,
        outer_lvl_or_len: usize,
        outer_count: usize,
        inner_lvl: usize,
        target_len: usize,
        op_len: usize,
        do_unary_leaf2: bool,
        both_dirs: bool,
    ) {
        let inner = self.cache_levels[inner_lvl].as_ref().unwrap();
        if outer_count == 0 || inner.count == 0 {
            return;
        }
        let leaf_mask = self.op_mask(op_len, target_len, true, false);
        let bs_mask = self.op_mask(op_len, target_len, true, true);
        if leaf_mask == 0 && bs_mask == 0 {
            return;
        }

        let (o_dims, o_meta, o_vc, o_base, o_stride, o_gbase) =
            self.src_args(is_root, outer_lvl_or_len);
        let addr =
            self.addr_type_for(&[&self.all_cache_out_dims, &o_dims, &self.d_frontier_traces]);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);

        if GPU_BUCKETING && leaf_mask != 0 {
            let flags = pack_kernel_flags(
                is_root,
                swap_oi,
                do_unary_leaf2,
                false,
                self.goal_is_binary,
                both_dirs,
            );
            unsafe {
                k_bin_leaf_fast::launch_unchecked(
                    &self.client,
                    Self::grid_1d(outer_count as u64),
                    dim,
                    addr,
                    leaf_mask,
                    self.unary_all_mask,
                    self.unary_leaf_mask,
                    flags,
                    (outer_lvl_or_len + 1) as u32,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&o_dims),
                    Self::buf::<u32>(&o_meta),
                    Self::buf::<u64>(&o_vc),
                    outer_lvl_or_len as u32,
                    o_base,
                    o_stride,
                    outer_count,
                    o_gbase,
                    inner_lvl as u32,
                    inner.out_dims_base,
                    inner.count,
                    Self::buf::<u32>(&inner.meta),
                    Self::buf::<u64>(&inner.var_counts),
                    inner.global_id_base,
                    Self::buf::<Num>(&inner.bkt_out0),
                    Self::buf::<u64>(&inner.bkt_ranges),
                    Self::buf::<u64>(&inner.out0_hash),
                    inner.num_buckets,
                    inner.out0_hash_mask,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<Num>(&self.d_inputs),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
        }

        if bs_mask == 0 {
            return;
        }

        let gx = (outer_count as u64)
            .div_ceil(BLOCK_SIZE as u64)
            .clamp(1, MAX_GRID_X as u64) as u32;
        let scan_flags = pack_kernel_flags(is_root, swap_oi, false, false, false, both_dirs);

        if GPU_BUCKETING {
            let n_bkts = inner.num_scan_buckets;
            let mut gy = 1u32;
            let mut bkts_per_y = n_bkts;
            if (gx as u64) < BSCAN_MIN_GRID_X && n_bkts > BLOCK_SIZE {
                gy = BSCAN_MAX_GRID_Y.min(n_bkts.div_ceil(BLOCK_SIZE)) as u32;
                bkts_per_y = n_bkts.div_ceil(gy as usize);
            }

            let mut rem = bs_mask;
            while rem != 0 {
                let chunk_mask = next_mask_chunk(&mut rem, MASK_CHUNK_BITS);
                unsafe {
                    k_bin_leaf_bucket_scan::launch_unchecked(
                        &self.client,
                        CubeCount::Static(gx, gy, 1),
                        dim,
                        addr,
                        chunk_mask,
                        scan_flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<Num>(&o_dims),
                        Self::buf::<u32>(&o_meta),
                        Self::buf::<u64>(&o_vc),
                        outer_lvl_or_len as u32,
                        o_base,
                        o_stride,
                        outer_count,
                        o_gbase,
                        inner_lvl as u32,
                        inner.out_dims_base,
                        inner.count,
                        Self::buf::<u32>(&inner.meta),
                        Self::buf::<u64>(&inner.var_counts),
                        inner.global_id_base,
                        Self::buf::<Num>(&inner.scan_bkt_out0),
                        Self::buf::<u64>(&inner.scan_bkt_ranges),
                        n_bkts,
                        bkts_per_y,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<Num>(&self.d_inputs),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                }
            }
        } else {
            let inner_cnt = inner.count;
            let mut gy = 1u32;
            let mut items_per_y = inner_cnt;
            if (gx as u64) < BSCAN_MIN_GRID_X && inner_cnt > BLOCK_SIZE {
                gy = BSCAN_MAX_GRID_Y.min(inner_cnt.div_ceil(BLOCK_SIZE)) as u32;
                items_per_y = inner_cnt.div_ceil(gy as usize);
            }

            let mut rem = bs_mask;
            while rem != 0 {
                let chunk_mask = next_mask_chunk(&mut rem, MASK_CHUNK_BITS);
                unsafe {
                    k_bin_leaf_flat::launch_unchecked(
                        &self.client,
                        CubeCount::Static(gx, gy, 1),
                        dim,
                        addr,
                        chunk_mask,
                        scan_flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<Num>(&o_dims),
                        Self::buf::<u32>(&o_meta),
                        Self::buf::<u64>(&o_vc),
                        outer_lvl_or_len as u32,
                        o_base,
                        o_stride,
                        outer_count,
                        o_gbase,
                        inner_lvl as u32,
                        inner.out_dims_base,
                        inner.count,
                        Self::buf::<u32>(&inner.meta),
                        Self::buf::<u64>(&inner.var_counts),
                        inner.global_id_base,
                        items_per_y,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<Num>(&self.d_inputs),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                }
            }
        }
    }

    fn next_pair_batch(
        l_pos: usize,
        left_count: usize,
        r_pos: usize,
        r_count: usize,
        target_pairs: u64,
    ) -> (usize, usize) {
        let rem_r = r_count - r_pos;
        if r_pos == 0 {
            let rem_pairs = (left_count - l_pos) as u64 * r_count as u64;
            if rem_pairs <= target_pairs {
                (left_count - l_pos, r_count)
            } else if r_count as u64 > target_pairs {
                (1, target_pairs as usize)
            } else {
                let bl = ((left_count - l_pos) as u64)
                    .min(target_pairs / r_count as u64)
                    .max(1) as usize;
                (bl, r_count)
            }
        } else {
            (1, rem_r.min(target_pairs as usize))
        }
    }

    fn launch_bin_preleaf_unary(
        &self,
        is_root: bool,
        left_lvl_or_len: usize,
        left_count: usize,
        right_lvl: usize,
        target_len: usize,
        op_len: usize,
    ) {
        let right = self.cache_levels[right_lvl].as_ref().unwrap();
        let op_mask = self.op_mask(op_len, target_len, false, false);
        if left_count == 0 || right.count == 0 || op_mask == 0 {
            return;
        }
        let (l_dims, l_meta, l_vc, l_base, l_stride, l_gbase) =
            self.src_args(is_root, left_lvl_or_len);
        let addr =
            self.addr_type_for(&[&self.all_cache_out_dims, &l_dims, &self.d_frontier_traces]);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);
        let flags = pack_kernel_flags(is_root, false, false, false, self.goal_is_binary, false);

        let (mut l_pos, mut r_pos) = (0usize, 0usize);
        while l_pos < left_count {
            let (batch_l, batch_r) =
                Self::next_pair_batch(l_pos, left_count, r_pos, right.count, MAX_PAIRS_PER_BATCH);
            unsafe {
                k_bin_preleaf_unary::launch_unchecked(
                    &self.client,
                    Self::grid_1d(batch_l as u64 * batch_r as u64),
                    dim,
                    addr,
                    op_mask,
                    self.unary_leaf_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&l_dims),
                    Self::buf::<u32>(&l_meta),
                    Self::buf::<u64>(&l_vc),
                    left_lvl_or_len as u32,
                    l_base,
                    l_stride,
                    l_pos,
                    batch_l,
                    l_gbase,
                    right.out_dims_base,
                    right.count,
                    Self::buf::<u32>(&right.meta),
                    Self::buf::<u64>(&right.var_counts),
                    r_pos,
                    batch_r,
                    right.global_id_base,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<Num>(&self.d_inputs),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
            r_pos += batch_r;
            if r_pos >= right.count {
                r_pos = 0;
                l_pos += batch_l;
            }
        }
    }

    pub(super) fn fused_bin_nonroot_batched(
        &self,
        parent_level: usize,
        parent_count: usize,
        r_lvl: usize,
        target_len: usize,
        op_len: usize,
    ) {
        let op_mask = self.op_mask(op_len, target_len, false, false);
        let right = self.cache_levels[r_lvl].as_ref().unwrap();
        if parent_count == 0 || right.count == 0 || op_mask == 0 {
            return;
        }
        let c1 = self.cache_levels[1].as_ref().unwrap();
        let c2 = self.cache_levels[2].as_ref().unwrap();
        let (s_dims, s_meta, s_vc, s_base, s_stride, _) = self.src_args(false, parent_level);
        let addr = self.addr_type_for(&[
            &self.all_cache_out_dims,
            &s_dims,
            &self.d_frontier_traces,
            &self.d_global_hash,
        ]);
        let flags = pack_kernel_flags(
            false,
            false,
            false,
            target_len <= GLOBAL_HASH_DEDUPE_MAX_LVL,
            self.goal_is_binary,
            false,
        );
        let preleaf_fast = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, false);
        let preleaf_bscan = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, true);
        let preleaf_nonleaf = self.op_mask(1, MAX_LENGTH.saturating_sub(1), false, false);
        let max_op1_fast = self.op_mask(1, MAX_LENGTH, true, false);
        let max_op1_bscan = self.op_mask(1, MAX_LENGTH, true, true);
        let max_op2_fast = self.op_mask(2, MAX_LENGTH, true, false);
        let max_op2_bscan = self.op_mask(2, MAX_LENGTH, true, true);
        unsafe {
            k_fused_bin_nonroot::launch_unchecked(
                &self.client,
                Self::grid_1d(parent_count as u64),
                CubeDim::new_1d(BLOCK_SIZE as u32),
                addr,
                op_mask,
                preleaf_fast,
                preleaf_bscan,
                preleaf_nonleaf,
                max_op1_fast,
                max_op1_bscan,
                max_op2_fast,
                max_op2_bscan,
                self.unary_all_mask,
                self.unary_leaf_mask,
                flags,
                Self::buf::<Num>(&self.all_cache_out_dims),
                Self::buf::<u64>(&self.d_cache_lvl_info),
                Self::buf::<u32>(&self.d_hash_bloom),
                self.bloom_word_mask,
                Self::buf::<u64>(&self.d_global_hash),
                self.global_hash_mask,
                Self::buf::<Num>(&s_dims),
                Self::buf::<u32>(&s_meta),
                Self::buf::<u64>(&s_vc),
                parent_level as u32,
                s_base,
                s_stride,
                parent_count,
                Self::buf::<u32>(&right.meta),
                Self::buf::<u64>(&right.var_counts),
                right.global_id_base,
                right.out_dims_base,
                right.count,
                target_len as u32,
                c1.out_dims_base,
                c1.count,
                Self::buf::<u32>(&c1.meta),
                Self::buf::<u64>(&c1.var_counts),
                c1.global_id_base,
                Self::buf::<Num>(&c1.bkt_out0),
                Self::buf::<u64>(&c1.bkt_ranges),
                Self::buf::<u64>(&c1.out0_hash),
                c1.num_buckets,
                c1.out0_hash_mask,
                c2.out_dims_base,
                c2.count,
                Self::buf::<u32>(&c2.meta),
                Self::buf::<u64>(&c2.var_counts),
                c2.global_id_base,
                Self::buf::<Num>(&c2.bkt_out0),
                Self::buf::<u64>(&c2.bkt_ranges),
                Self::buf::<u64>(&c2.out0_hash),
                c2.num_buckets,
                c2.out0_hash_mask,
                Self::buf::<Num>(&self.d_goal),
                Self::buf::<Num>(&self.d_inputs),
                Self::buf::<u32>(&self.d_frontier_traces),
                Self::buf::<u32>(&self.d_trace_bases),
                Self::buf::<u32>(&self.d_local_trace_bases),
                Self::buf::<u32>(&self.d_matches),
                Self::buf::<u32>(&self.d_match_count),
            );
        }
    }

    pub(super) fn fused_bin_root(
        &self,
        l_lvl: usize,
        r_lvl: usize,
        target_len: usize,
        op_len: usize,
    ) {
        let op_mask = self.op_mask(op_len, target_len, false, false);
        let left = self.cache_levels[l_lvl].as_ref().unwrap();
        let right = self.cache_levels[r_lvl].as_ref().unwrap();
        if left.count == 0 || right.count == 0 || op_mask == 0 {
            return;
        }
        let c1 = self.cache_levels[1].as_ref().unwrap();
        let c2 = self.cache_levels[2].as_ref().unwrap();
        let addr = self.addr_type_for(&[&self.all_cache_out_dims, &self.d_global_hash]);
        let flags = pack_kernel_flags(
            true,
            false,
            false,
            target_len <= GLOBAL_HASH_DEDUPE_MAX_LVL,
            self.goal_is_binary,
            false,
        );
        let preleaf_fast = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, false);
        let preleaf_bscan = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, true);
        let preleaf_nonleaf = self.op_mask(1, MAX_LENGTH.saturating_sub(1), false, false);
        let max_op1_fast = self.op_mask(1, MAX_LENGTH, true, false);
        let max_op1_bscan = self.op_mask(1, MAX_LENGTH, true, true);
        let max_op2_fast = self.op_mask(2, MAX_LENGTH, true, false);
        let max_op2_bscan = self.op_mask(2, MAX_LENGTH, true, true);
        unsafe {
            k_fused_bin_root::launch_unchecked(
                &self.client,
                Self::grid_1d(left.count as u64 * right.count as u64),
                CubeDim::new_1d(BLOCK_SIZE as u32),
                addr,
                op_mask,
                preleaf_fast,
                preleaf_bscan,
                preleaf_nonleaf,
                max_op1_fast,
                max_op1_bscan,
                max_op2_fast,
                max_op2_bscan,
                self.unary_all_mask,
                self.unary_leaf_mask,
                flags,
                Self::buf::<Num>(&self.all_cache_out_dims),
                Self::buf::<u64>(&self.d_cache_lvl_info),
                Self::buf::<u32>(&self.d_hash_bloom),
                self.bloom_word_mask,
                Self::buf::<u64>(&self.d_global_hash),
                self.global_hash_mask,
                Self::buf::<u32>(&left.meta),
                Self::buf::<u64>(&left.var_counts),
                left.out_dims_base,
                left.count,
                left.global_id_base,
                Self::buf::<u32>(&right.meta),
                Self::buf::<u64>(&right.var_counts),
                right.out_dims_base,
                right.count,
                right.global_id_base,
                target_len as u32,
                c1.out_dims_base,
                c1.count,
                Self::buf::<u32>(&c1.meta),
                Self::buf::<u64>(&c1.var_counts),
                c1.global_id_base,
                Self::buf::<Num>(&c1.bkt_out0),
                Self::buf::<u64>(&c1.bkt_ranges),
                Self::buf::<u64>(&c1.out0_hash),
                c1.num_buckets,
                c1.out0_hash_mask,
                c2.out_dims_base,
                c2.count,
                Self::buf::<u32>(&c2.meta),
                Self::buf::<u64>(&c2.var_counts),
                c2.global_id_base,
                Self::buf::<Num>(&c2.bkt_out0),
                Self::buf::<u64>(&c2.bkt_ranges),
                Self::buf::<u64>(&c2.out0_hash),
                c2.num_buckets,
                c2.out0_hash_mask,
                Self::buf::<Num>(&self.d_goal),
                Self::buf::<Num>(&self.d_inputs),
                Self::buf::<u32>(&self.d_local_trace_bases),
                Self::buf::<u32>(&self.d_matches),
                Self::buf::<u32>(&self.d_match_count),
            );
        }
    }

    pub(super) fn fused_unary(&self, parent_level: usize, parent_count: usize, target_len: usize) {
        if parent_count == 0 || self.unary_all_mask == 0 {
            return;
        }
        let c1 = self.cache_levels[1].as_ref().unwrap();
        let c2 = self.cache_levels[2].as_ref().unwrap();
        let (s_dims, s_meta, s_vc, s_base, s_stride, _) = self.src_args(false, parent_level);
        let addr = self.addr_type_for(&[
            &self.all_cache_out_dims,
            &s_dims,
            &self.d_frontier_traces,
            &self.d_global_hash,
        ]);
        let flags = pack_kernel_flags(
            false,
            false,
            false,
            target_len <= GLOBAL_HASH_DEDUPE_MAX_LVL,
            self.goal_is_binary,
            false,
        );
        let preleaf_fast = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, false);
        let preleaf_bscan = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, true);
        let preleaf_nonleaf = self.op_mask(1, MAX_LENGTH.saturating_sub(1), false, false);
        let max_op1_fast = self.op_mask(1, MAX_LENGTH, true, false);
        let max_op1_bscan = self.op_mask(1, MAX_LENGTH, true, true);
        let max_op2_fast = self.op_mask(2, MAX_LENGTH, true, false);
        let max_op2_bscan = self.op_mask(2, MAX_LENGTH, true, true);
        unsafe {
            k_fused_unary::launch_unchecked(
                &self.client,
                Self::grid_1d(parent_count as u64),
                CubeDim::new_1d(BLOCK_SIZE as u32),
                addr,
                self.unary_all_mask,
                preleaf_fast,
                preleaf_bscan,
                preleaf_nonleaf,
                max_op1_fast,
                max_op1_bscan,
                max_op2_fast,
                max_op2_bscan,
                self.unary_leaf_mask,
                flags,
                Self::buf::<Num>(&self.all_cache_out_dims),
                Self::buf::<u64>(&self.d_cache_lvl_info),
                Self::buf::<u32>(&self.d_hash_bloom),
                self.bloom_word_mask,
                Self::buf::<u64>(&self.d_global_hash),
                self.global_hash_mask,
                Self::buf::<Num>(&s_dims),
                Self::buf::<u32>(&s_meta),
                Self::buf::<u64>(&s_vc),
                parent_level as u32,
                s_base,
                s_stride,
                parent_count,
                target_len as u32,
                c1.out_dims_base,
                c1.count,
                Self::buf::<u32>(&c1.meta),
                Self::buf::<u64>(&c1.var_counts),
                c1.global_id_base,
                Self::buf::<Num>(&c1.bkt_out0),
                Self::buf::<u64>(&c1.bkt_ranges),
                Self::buf::<u64>(&c1.out0_hash),
                c1.num_buckets,
                c1.out0_hash_mask,
                c2.out_dims_base,
                c2.count,
                Self::buf::<u32>(&c2.meta),
                Self::buf::<u64>(&c2.var_counts),
                c2.global_id_base,
                Self::buf::<Num>(&c2.bkt_out0),
                Self::buf::<u64>(&c2.bkt_ranges),
                Self::buf::<u64>(&c2.out0_hash),
                c2.num_buckets,
                c2.out0_hash_mask,
                Self::buf::<Num>(&self.d_goal),
                Self::buf::<Num>(&self.d_inputs),
                Self::buf::<u32>(&self.d_frontier_traces),
                Self::buf::<u32>(&self.d_trace_bases),
                Self::buf::<u32>(&self.d_local_trace_bases),
                Self::buf::<u32>(&self.d_matches),
                Self::buf::<u32>(&self.d_match_count),
            );
        }
    }

    pub(super) fn fused_parens(&self, parent_level: usize, parent_count: usize, target_len: usize) {
        if parent_count == 0 {
            return;
        }
        let c1 = self.cache_levels[1].as_ref().unwrap();
        let c2 = self.cache_levels[2].as_ref().unwrap();
        let (s_dims, s_meta, s_vc, s_base, s_stride, _) = self.src_args(false, parent_level);
        let addr = self.addr_type_for(&[
            &self.all_cache_out_dims,
            &s_dims,
            &self.d_frontier_traces,
            &self.d_global_hash,
        ]);
        let flags = pack_kernel_flags(
            false,
            false,
            false,
            target_len <= GLOBAL_HASH_DEDUPE_MAX_LVL,
            self.goal_is_binary,
            false,
        );
        let preleaf_fast = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, false);
        let preleaf_bscan = self.op_mask(1, MAX_LENGTH.saturating_sub(1), true, true);
        let preleaf_nonleaf = self.op_mask(1, MAX_LENGTH.saturating_sub(1), false, false);
        let max_op1_fast = self.op_mask(1, MAX_LENGTH, true, false);
        let max_op1_bscan = self.op_mask(1, MAX_LENGTH, true, true);
        let max_op2_fast = self.op_mask(2, MAX_LENGTH, true, false);
        let max_op2_bscan = self.op_mask(2, MAX_LENGTH, true, true);
        unsafe {
            k_fused_parens::launch_unchecked(
                &self.client,
                Self::grid_1d(parent_count as u64),
                CubeDim::new_1d(BLOCK_SIZE as u32),
                addr,
                preleaf_fast,
                preleaf_bscan,
                preleaf_nonleaf,
                max_op1_fast,
                max_op1_bscan,
                max_op2_fast,
                max_op2_bscan,
                self.unary_all_mask,
                self.unary_leaf_mask,
                flags,
                Self::buf::<Num>(&self.all_cache_out_dims),
                Self::buf::<u64>(&self.d_cache_lvl_info),
                Self::buf::<u32>(&self.d_hash_bloom),
                self.bloom_word_mask,
                Self::buf::<u64>(&self.d_global_hash),
                self.global_hash_mask,
                Self::buf::<Num>(&s_dims),
                Self::buf::<u32>(&s_meta),
                Self::buf::<u64>(&s_vc),
                parent_level as u32,
                s_base,
                s_stride,
                parent_count,
                target_len as u32,
                c1.out_dims_base,
                c1.count,
                Self::buf::<u32>(&c1.meta),
                Self::buf::<u64>(&c1.var_counts),
                c1.global_id_base,
                Self::buf::<Num>(&c1.bkt_out0),
                Self::buf::<u64>(&c1.bkt_ranges),
                Self::buf::<u64>(&c1.out0_hash),
                c1.num_buckets,
                c1.out0_hash_mask,
                c2.out_dims_base,
                c2.count,
                Self::buf::<u32>(&c2.meta),
                Self::buf::<u64>(&c2.var_counts),
                c2.global_id_base,
                Self::buf::<Num>(&c2.bkt_out0),
                Self::buf::<u64>(&c2.bkt_ranges),
                Self::buf::<u64>(&c2.out0_hash),
                c2.num_buckets,
                c2.out0_hash_mask,
                Self::buf::<Num>(&self.d_goal),
                Self::buf::<Num>(&self.d_inputs),
                Self::buf::<u32>(&self.d_frontier_traces),
                Self::buf::<u32>(&self.d_trace_bases),
                Self::buf::<u32>(&self.d_local_trace_bases),
                Self::buf::<u32>(&self.d_matches),
                Self::buf::<u32>(&self.d_match_count),
            );
        }
    }

    pub(super) fn emit_bin_nonleaf_batched(
        &mut self,
        is_root: bool,
        left_lvl_or_len: usize,
        left_count: usize,
        right_lvl: usize,
        target_len: usize,
        op_len: usize,
    ) -> Result<(), String> {
        if target_len + 1 == MAX_LENGTH {
            self.launch_bin_preleaf_unary(
                is_root,
                left_lvl_or_len,
                left_count,
                right_lvl,
                target_len,
                op_len,
            );
            return Ok(());
        }

        let r_count = self.cache_levels[right_lvl].as_ref().unwrap().count;
        let op_mask = self.op_mask(op_len, target_len, false, false);
        let n_ops = op_mask.count_ones() as u64;
        if left_count == 0 || r_count == 0 || n_ops == 0 {
            return Ok(());
        }

        let max_fanout = n_ops * if is_root { 1 } else { 2 };
        let prune_by_hash = target_len <= GLOBAL_HASH_DEDUPE_MAX_LVL;

        let (mut l_pos, mut r_pos) = (0usize, 0usize);
        let mut cap_pairs = MAX_PAIRS_PER_BATCH;

        while l_pos < left_count {
            self.ensure_frontier_space(target_len, max_fanout)?;
            let (cap_u64, threshold, h_upper) = {
                let dst = self.frontiers[target_len].as_ref().unwrap();
                (dst.cap as u64, dst.flush_threshold, dst.h_upper)
            };
            let mut free_slots = cap_u64 - h_upper;
            let safe_pairs = free_slots / max_fanout;
            let rem_pairs =
                ((left_count - l_pos) as u64 - 1) * (r_count as u64) + (r_count - r_pos) as u64;

            if safe_pairs >= rem_pairs || safe_pairs >= DIRECT_SAFE_PAIR_MIN {
                let target_p = safe_pairs.min(MAX_PAIRS_PER_BATCH);
                let (batch_l, batch_r) =
                    Self::next_pair_batch(l_pos, left_count, r_pos, r_count, target_p);
                let worst_out = batch_l as u64 * batch_r as u64 * max_fanout;
                self.dispatch_bin_nonleaf_emit(
                    is_root,
                    op_mask,
                    prune_by_hash,
                    left_lvl_or_len,
                    l_pos,
                    batch_l,
                    right_lvl,
                    r_pos,
                    batch_r,
                    target_len,
                );
                let fl = self.frontiers[target_len].as_mut().unwrap();
                fl.h_upper += worst_out;
                fl.exact = false;
                r_pos += batch_r;
                if r_pos >= r_count {
                    r_pos = 0;
                    l_pos += batch_l;
                }
                continue;
            }

            if h_upper >= threshold as u64 || free_slots < max_fanout * MIN_ASYNC_PAIRS {
                // Exact (post-sync/reset, no emits since): h_count is
                // already the device count, skip the readback.
                if !self.frontiers[target_len].as_ref().unwrap().exact {
                    self.sync_frontier_count(target_len)?;
                }
                let real_count = self.frontiers[target_len].as_ref().unwrap().h_count;
                if real_count >= threshold {
                    self.flush_frontier_level(target_len)?;
                    continue;
                }
                free_slots = cap_u64 - self.frontiers[target_len].as_ref().unwrap().h_upper;
                if free_slots / max_fanout >= DIRECT_SAFE_PAIR_MIN {
                    continue;
                }
            }

            let (mut batch_l, mut batch_r) = Self::next_pair_batch(
                l_pos,
                left_count,
                r_pos,
                r_count,
                cap_pairs.min(MAX_PAIRS_PER_BATCH),
            );

            let worst_out = batch_l as u64 * batch_r as u64 * max_fanout;
            if worst_out <= free_slots {
                self.dispatch_bin_nonleaf_emit(
                    is_root,
                    op_mask,
                    prune_by_hash,
                    left_lvl_or_len,
                    l_pos,
                    batch_l,
                    right_lvl,
                    r_pos,
                    batch_r,
                    target_len,
                );
                let fl = self.frontiers[target_len].as_mut().unwrap();
                fl.h_upper += worst_out;
                fl.exact = false;
            } else {
                loop {
                    let total_pairs = batch_l as u64 * batch_r as u64;
                    let cand_count = self.dispatch_bin_nonleaf_count(
                        is_root,
                        op_mask,
                        left_lvl_or_len,
                        l_pos,
                        batch_l,
                        right_lvl,
                        r_pos,
                        batch_r,
                        target_len,
                    )?;
                    if cand_count == 0 {
                        break;
                    }
                    if cand_count as u64 <= free_slots {
                        self.dispatch_bin_nonleaf_emit(
                            is_root,
                            op_mask,
                            prune_by_hash,
                            left_lvl_or_len,
                            l_pos,
                            batch_l,
                            right_lvl,
                            r_pos,
                            batch_r,
                            target_len,
                        );
                        let fl = self.frontiers[target_len].as_mut().unwrap();
                        fl.h_upper += cand_count as u64;
                        fl.exact = false;
                        let scale = (free_slots as f64 / cand_count as f64) * BATCH_SCALE_FIT;
                        cap_pairs =
                            ((total_pairs as f64 * scale) as u64).clamp(1, MAX_PAIRS_PER_BATCH);
                        break;
                    }

                    if batch_l == 1 && batch_r == 1 {
                        if self.frontiers[target_len].as_ref().unwrap().h_upper > 0 {
                            self.flush_frontier_level(target_len)?;
                            free_slots = cap_u64;
                            if cand_count as u64 <= free_slots {
                                self.dispatch_bin_nonleaf_emit(
                                    is_root,
                                    op_mask,
                                    prune_by_hash,
                                    left_lvl_or_len,
                                    l_pos,
                                    batch_l,
                                    right_lvl,
                                    r_pos,
                                    batch_r,
                                    target_len,
                                );
                                let fl = self.frontiers[target_len].as_mut().unwrap();
                                fl.h_upper += cand_count as u64;
                                fl.exact = false;
                                break;
                            }
                        }
                        return Err(format!(
                            "Frontier level {target_len} cap ({cap_u64}) is smaller than single-pair cand_count ({cand_count})"
                        ));
                    }

                    let ratio = (free_slots as f64 / cand_count as f64) * BATCH_SCALE_SHRINK;
                    cap_pairs = ((total_pairs as f64 * ratio) as u64).max(1);
                    if batch_l > 1 {
                        batch_l = ((batch_l as f64 * ratio) as usize).min(batch_l - 1).max(1);
                    } else {
                        batch_r = ((batch_r as f64 * ratio) as usize).min(batch_r - 1).max(1);
                    }
                }
            }

            r_pos += batch_r;
            if r_pos >= r_count {
                r_pos = 0;
                l_pos += batch_l;
            }
        }
        Ok(())
    }

    fn dispatch_bin_nonleaf_count(
        &self,
        is_root: bool,
        op_mask: u64,
        left_lvl_or_len: usize,
        l_pos: usize,
        batch_l: usize,
        right_lvl: usize,
        r_pos: usize,
        batch_r: usize,
        target_len: usize,
    ) -> Result<u32, String> {
        self.zero_u32(&self.d_cand_count);
        let (_, l_meta, l_vc, _, _, l_gbase) = self.src_args(is_root, left_lvl_or_len);
        let right = self.cache_levels[right_lvl].as_ref().unwrap();
        let addr = self.addr_type_for(&[&l_meta, &l_vc, &right.meta, &right.var_counts]);
        let flags = pack_kernel_flags(is_root, false, false, false, false, false);

        unsafe {
            k_bin_nonleaf_count::launch_unchecked(
                &self.client,
                Self::grid_1d(batch_l as u64 * batch_r as u64),
                CubeDim::new_1d(BLOCK_SIZE as u32),
                addr,
                op_mask,
                flags,
                Self::buf::<u32>(&l_meta),
                Self::buf::<u64>(&l_vc),
                l_pos,
                batch_l,
                l_gbase,
                Self::buf::<u32>(&right.meta),
                Self::buf::<u64>(&right.var_counts),
                r_pos,
                batch_r,
                right.global_id_base,
                target_len as u32,
                Self::buf::<u32>(&self.d_cand_count),
            );
        }
        self.read_u32(&self.d_cand_count)
    }

    fn dispatch_bin_nonleaf_emit(
        &self,
        is_root: bool,
        op_mask: u64,
        prune_by_hash: bool,
        left_lvl_or_len: usize,
        l_pos: usize,
        batch_l: usize,
        right_lvl: usize,
        r_pos: usize,
        batch_r: usize,
        target_len: usize,
    ) {
        let (l_dims, l_meta, l_vc, l_base, l_stride, l_gbase) =
            self.src_args(is_root, left_lvl_or_len);
        let right = self.cache_levels[right_lvl].as_ref().unwrap();
        let dst = self.frontiers[target_len].as_ref().unwrap();
        let addr = self.addr_type_for(&[
            &self.all_cache_out_dims,
            &l_dims,
            &dst.out_dims,
            &self.d_frontier_traces,
            &self.d_global_hash,
        ]);
        let cube_count = Self::grid_1d(batch_l as u64 * batch_r as u64);
        let cube_dim = CubeDim::new_1d(BLOCK_SIZE as u32);
        let flags = pack_kernel_flags(is_root, false, false, prune_by_hash, false, false);

        let mut rem = op_mask;
        while rem != 0 {
            let chunk_mask = next_mask_chunk(&mut rem, MASK_CHUNK_BITS);
            unsafe {
                k_bin_nonleaf_emit::launch_unchecked(
                    &self.client,
                    cube_count.clone(),
                    cube_dim,
                    addr,
                    chunk_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<u64>(&self.d_cache_lvl_info),
                    Self::buf::<u32>(&self.d_hash_bloom),
                    self.bloom_word_mask,
                    Self::buf::<u64>(&self.d_global_hash),
                    self.global_hash_mask,
                    Self::buf::<Num>(&l_dims),
                    Self::buf::<u32>(&l_meta),
                    Self::buf::<u64>(&l_vc),
                    left_lvl_or_len as u32,
                    l_base,
                    l_stride,
                    l_pos,
                    batch_l,
                    l_gbase,
                    right.out_dims_base,
                    right.count,
                    Self::buf::<u32>(&right.meta),
                    Self::buf::<u64>(&right.var_counts),
                    r_pos,
                    batch_r,
                    right.global_id_base,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<Num>(&self.d_inputs),
                    Self::buf::<Num>(&dst.out_dims),
                    Self::buf::<u32>(&dst.meta),
                    Self::buf::<u64>(&dst.var_counts),
                    dst.cap,
                    Self::buf::<u32>(&dst.d_count),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    dst.trace_base,
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
        }
    }

    pub(super) fn emit_unary_batched(
        &mut self,
        is_root: bool,
        src_lvl_or_len: usize,
        src_count: usize,
        target_len: usize,
    ) -> Result<(), String> {
        if src_count == 0 || self.unary_all_mask == 0 {
            return Ok(());
        }
        let (s_dims, s_meta, s_vc, s_base, s_stride, s_gbase) =
            self.src_args(is_root, src_lvl_or_len);

        if target_len >= MAX_LENGTH - 1 {
            let two_step = target_len + 1 == MAX_LENGTH;
            if self.unary_leaf_mask == 0 {
                return Ok(());
            }
            let addr =
                self.addr_type_for(&[&self.all_cache_out_dims, &s_dims, &self.d_frontier_traces]);
            let flags =
                pack_kernel_flags(is_root, false, two_step, false, self.goal_is_binary, false);
            unsafe {
                k_unary_leaf::launch_unchecked(
                    &self.client,
                    Self::grid_1d(src_count as u64),
                    CubeDim::new_1d(BLOCK_SIZE as u32),
                    addr,
                    self.unary_all_mask,
                    self.unary_leaf_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&s_dims),
                    Self::buf::<u32>(&s_meta),
                    Self::buf::<u64>(&s_vc),
                    src_lvl_or_len as u32,
                    s_base,
                    s_stride,
                    src_count,
                    s_gbase,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<Num>(&self.d_inputs),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
            return Ok(());
        }

        self.emit_frontier_unary_or_parens_batched(
            false,
            is_root,
            src_lvl_or_len,
            src_count,
            target_len,
            s_dims,
            s_meta,
            s_vc,
            s_base,
            s_stride,
            s_gbase,
        )
    }

    pub(super) fn emit_parens_batched(
        &mut self,
        is_root: bool,
        src_lvl_or_len: usize,
        src_count: usize,
        target_len: usize,
    ) -> Result<(), String> {
        if src_count == 0
            || target_len < 4
            || target_len > MAX_LENGTH
            || Self::is_leaf_parens(target_len)
        {
            return Ok(());
        }
        let (s_dims, s_meta, s_vc, s_base, s_stride, s_gbase) =
            self.src_args(is_root, src_lvl_or_len);

        if target_len + 1 == MAX_LENGTH {
            let addr =
                self.addr_type_for(&[&self.all_cache_out_dims, &s_dims, &self.d_frontier_traces]);
            let flags = pack_kernel_flags(is_root, false, false, false, self.goal_is_binary, false);
            unsafe {
                k_parens_unary_leaf::launch_unchecked(
                    &self.client,
                    Self::grid_1d(src_count as u64),
                    CubeDim::new_1d(BLOCK_SIZE as u32),
                    addr,
                    self.unary_leaf_mask,
                    flags,
                    Self::buf::<Num>(&self.all_cache_out_dims),
                    Self::buf::<Num>(&s_dims),
                    Self::buf::<u32>(&s_meta),
                    Self::buf::<u64>(&s_vc),
                    src_lvl_or_len as u32,
                    s_base,
                    s_stride,
                    src_count,
                    s_gbase,
                    target_len as u32,
                    Self::buf::<Num>(&self.d_goal),
                    Self::buf::<Num>(&self.d_inputs),
                    Self::buf::<u32>(&self.d_frontier_traces),
                    Self::buf::<u32>(&self.d_trace_bases),
                    Self::buf::<u32>(&self.d_matches),
                    Self::buf::<u32>(&self.d_match_count),
                );
            }
            return Ok(());
        }

        self.emit_frontier_unary_or_parens_batched(
            true,
            is_root,
            src_lvl_or_len,
            src_count,
            target_len,
            s_dims,
            s_meta,
            s_vc,
            s_base,
            s_stride,
            s_gbase,
        )
    }

    fn emit_frontier_unary_or_parens_batched(
        &mut self,
        is_parens: bool,
        is_root: bool,
        src_lvl_or_len: usize,
        src_count: usize,
        target_len: usize,
        s_dims: Handle,
        s_meta: Handle,
        s_vc: Handle,
        s_base: usize,
        s_stride: usize,
        s_gbase: u32,
    ) -> Result<(), String> {
        let fanout = if is_parens {
            1u64
        } else {
            self.unary_all_mask.count_ones() as u64
        };
        if fanout == 0 {
            return Ok(());
        }
        let prune_by_hash = target_len <= GLOBAL_HASH_DEDUPE_MAX_LVL;
        let flags = pack_kernel_flags(is_root, false, false, prune_by_hash, false, false);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);

        let mut pos = 0usize;
        while pos < src_count {
            self.ensure_frontier_space(target_len, fanout)?;
            let free_slots = {
                let dst = self.frontiers[target_len].as_ref().unwrap();
                dst.cap as u64 - dst.h_upper
            };
            let batch = (src_count - pos).min((free_slots / fanout).max(1) as usize);
            let dst = self.frontiers[target_len].as_ref().unwrap();
            let addr = self.addr_type_for(&[
                &self.all_cache_out_dims,
                &s_dims,
                &dst.out_dims,
                &self.d_frontier_traces,
                &self.d_global_hash,
            ]);

            unsafe {
                if is_parens {
                    k_parens_emit::launch_unchecked(
                        &self.client,
                        Self::grid_1d(batch as u64),
                        dim,
                        addr,
                        flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<u64>(&self.d_cache_lvl_info),
                        Self::buf::<u32>(&self.d_hash_bloom),
                        self.bloom_word_mask,
                        Self::buf::<u64>(&self.d_global_hash),
                        self.global_hash_mask,
                        Self::buf::<Num>(&s_dims),
                        Self::buf::<u32>(&s_meta),
                        Self::buf::<u64>(&s_vc),
                        src_lvl_or_len as u32,
                        s_base,
                        s_stride,
                        pos,
                        batch,
                        s_gbase,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<Num>(&self.d_inputs),
                        Self::buf::<Num>(&dst.out_dims),
                        Self::buf::<u32>(&dst.meta),
                        Self::buf::<u64>(&dst.var_counts),
                        dst.cap,
                        Self::buf::<u32>(&dst.d_count),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        dst.trace_base,
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                } else {
                    k_unary_emit::launch_unchecked(
                        &self.client,
                        Self::grid_1d(batch as u64),
                        dim,
                        addr,
                        self.unary_all_mask,
                        flags,
                        Self::buf::<Num>(&self.all_cache_out_dims),
                        Self::buf::<u64>(&self.d_cache_lvl_info),
                        Self::buf::<u32>(&self.d_hash_bloom),
                        self.bloom_word_mask,
                        Self::buf::<u64>(&self.d_global_hash),
                        self.global_hash_mask,
                        Self::buf::<Num>(&s_dims),
                        Self::buf::<u32>(&s_meta),
                        Self::buf::<u64>(&s_vc),
                        src_lvl_or_len as u32,
                        s_base,
                        s_stride,
                        pos,
                        batch,
                        s_gbase,
                        target_len as u32,
                        Self::buf::<Num>(&self.d_goal),
                        Self::buf::<Num>(&self.d_inputs),
                        Self::buf::<Num>(&dst.out_dims),
                        Self::buf::<u32>(&dst.meta),
                        Self::buf::<u64>(&dst.var_counts),
                        dst.cap,
                        Self::buf::<u32>(&dst.d_count),
                        Self::buf::<u32>(&self.d_frontier_traces),
                        dst.trace_base,
                        Self::buf::<u32>(&self.d_trace_bases),
                        Self::buf::<u32>(&self.d_matches),
                        Self::buf::<u32>(&self.d_match_count),
                    );
                }
            }
            let fl = self.frontiers[target_len].as_mut().unwrap();
            fl.h_upper += batch as u64 * fanout;
            fl.exact = false;
            pos += batch;
        }
        Ok(())
    }

    // Grow-only lazy allocation of the dedupe scratch. Returns false (and
    // permanently disables dedupe on allocation failure) when the scratch
    // cannot be obtained; callers then keep the exact baseline contents.
    pub(super) fn ensure_dedupe_scratch(&mut self, count: usize) -> bool {
        // Table sized for the whole count via `dedupe_table_len_for`
        // (capped, see ops.rs); each slice uses its own effective
        // length (see dedupe_frontier_level).
        let need_table = dedupe_table_len_for(count);
        if self.dedupe_table_len < need_table {
            self.d_dedupe_table = self.dummy_num.clone();
            self.dedupe_table_len = 0;
            let _ = self.client.memory_cleanup();
            let client = self.client.clone();
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                client.empty(need_table * std::mem::size_of::<u32>())
            }));
            match res {
                Ok(h) => {
                    self.d_dedupe_table = h;
                    self.dedupe_table_len = need_table;
                }
                Err(_) => {
                    self.dedupe_enabled = false;
                    return false;
                }
            }
        }
        if self.dedupe_slots_len < count {
            self.d_dedupe_slots = self.dummy_num.clone();
            self.dedupe_slots_len = 0;
            let _ = self.client.memory_cleanup();
            let client = self.client.clone();
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                client.empty(count * std::mem::size_of::<u32>())
            }));
            match res {
                Ok(h) => {
                    self.d_dedupe_slots = h;
                    self.dedupe_slots_len = count;
                }
                Err(_) => {
                    self.dedupe_enabled = false;
                    return false;
                }
            }
        }
        let need_chunk_dims = (DEDUPE_CHUNK_ITEMS * GOAL_LEN * std::mem::size_of::<Num>()) as u64;
        if self.d_dedupe_chunk_dims.size() < need_chunk_dims {
            let client = self.client.clone();
            let chunk = DEDUPE_CHUNK_ITEMS;
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                (
                    client.empty(chunk * GOAL_LEN * std::mem::size_of::<Num>()),
                    client.empty(chunk * std::mem::size_of::<u32>()),
                    client.empty(chunk * std::mem::size_of::<u64>()),
                    client.empty(chunk * TRACE_WORDS * std::mem::size_of::<u32>()),
                )
            }));
            match res {
                Ok((dims, meta, vc, traces)) => {
                    self.d_dedupe_chunk_dims = dims;
                    self.d_dedupe_chunk_meta = meta;
                    self.d_dedupe_chunk_vc = vc;
                    self.d_dedupe_chunk_traces = traces;
                }
                Err(_) => {
                    self.dedupe_enabled = false;
                    return false;
                }
            }
        }
        true
    }

    // Device-side within-frontier dedupe at flush entry. Marks exact
    // semantic duplicates (output dims + masked meta + var_counts) in a
    // device hash table, keeping each key's highest-precedence owner
    // (CPU add_to_cache dominance), then compacts the survivors in
    // place, chunk by chunk through fixed scratch, with one counter
    // readback per chunk. Returns the new frontier count. No-op when
    // disabled, below DEDUPE_MIN_COUNT items, or above FRONTIER_DEDUPE_MAX_LVL.
    pub(super) fn dedupe_frontier_level(
        &mut self,
        lvl: usize,
        count: usize,
    ) -> Result<usize, String> {
        if lvl > FRONTIER_DEDUPE_MAX_LVL {
            return Ok(count);
        }
        if !self.dedupe_enabled || count < DEDUPE_MIN_COUNT {
            return Ok(count);
        }
        if !self.ensure_dedupe_scratch(count) {
            return Ok(count);
        }
        let (cap, trace_base, dims_h, meta_h, vc_h, d_count_h) = {
            let fl = self.frontiers[lvl].as_ref().unwrap();
            (
                fl.cap,
                fl.trace_base,
                fl.out_dims.clone(),
                fl.meta.clone(),
                fl.var_counts.clone(),
                fl.d_count.clone(),
            )
        };
        let traces_h = self.d_frontier_traces.clone();
        let addr = self.addr_type_for(&[&dims_h, &traces_h]);
        let dim = CubeDim::new_1d(BLOCK_SIZE as u32);

        // Per slice: fill the table, mark duplicates, then compact its
        // chunks. `cumulative` (survivors so far) is <= the next chunk's
        // start, so each store range [cumulative, cumulative+survivors)
        // never touches unread source, across slices as well.
        let mut cumulative = 0usize;
        let mut slice_start = 0usize;
        while slice_start < count {
            let slice_len = (count - slice_start).min(DEDUPE_SLICE_ITEMS);
            let slice_end = slice_start + slice_len;
            // Effective length for this slice alone; the grow-only buffer
            // may be larger, but stale slots beyond it are never probed
            // (mask) and the fill re-zeros exactly the probed range.
            let table_len = dedupe_table_len_for(slice_len).min(self.dedupe_table_len);
            let table_mask = (table_len - 1) as u32;

            unsafe {
                k_fill_u32::launch_unchecked(
                    &self.client,
                    Self::grid_1d(table_len as u64),
                    dim,
                    AddressType::U32,
                    Self::buf::<u32>(&self.d_dedupe_table),
                    0u32,
                    table_len,
                );
                k_dedupe_mark::launch_unchecked(
                    &self.client,
                    Self::grid_1d(slice_len as u64),
                    dim,
                    addr,
                    slice_start,
                    slice_len,
                    cap,
                    table_mask,
                    table_len,
                    Self::buf::<Num>(&dims_h),
                    Self::buf::<u32>(&meta_h),
                    Self::buf::<u64>(&vc_h),
                    trace_base,
                    Self::buf::<u32>(&traces_h),
                    Self::buf::<u32>(&self.d_dedupe_table),
                    Self::buf::<u32>(&self.d_dedupe_slots),
                );
            }

            let mut start = slice_start;
            while start < slice_end {
                let chunk_len = (slice_end - start).min(DEDUPE_CHUNK_ITEMS);
                unsafe {
                    k_fill_u32::launch_unchecked(
                        &self.client,
                        Self::grid_1d(1),
                        dim,
                        AddressType::U32,
                        Self::buf::<u32>(&self.d_dedupe_out),
                        0u32,
                        1usize,
                    );
                    k_dedupe_chunk_copy::launch_unchecked(
                        &self.client,
                        Self::grid_1d(chunk_len as u64),
                        dim,
                        addr,
                        start,
                        chunk_len,
                        cap,
                        trace_base,
                        Self::buf::<Num>(&dims_h),
                        Self::buf::<u32>(&meta_h),
                        Self::buf::<u64>(&vc_h),
                        Self::buf::<u32>(&traces_h),
                        Self::buf::<u32>(&self.d_dedupe_slots),
                        Self::buf::<u32>(&self.d_dedupe_table),
                        Self::buf::<Num>(&self.d_dedupe_chunk_dims),
                        Self::buf::<u32>(&self.d_dedupe_chunk_meta),
                        Self::buf::<u64>(&self.d_dedupe_chunk_vc),
                        Self::buf::<u32>(&self.d_dedupe_chunk_traces),
                        Self::buf::<u32>(&self.d_dedupe_out),
                    );
                }
                let survivors = self.read_u32(&self.d_dedupe_out)? as usize;
                unsafe {
                    // Grid by survivors: the store loop is grid-stride
                    // over local < survivors (grid_1d clamps to >= 1
                    // block when survivors == 0 and the body never runs).
                    k_dedupe_chunk_store::launch_unchecked(
                        &self.client,
                        Self::grid_1d(survivors as u64),
                        dim,
                        addr,
                        cumulative,
                        survivors,
                        cap,
                        trace_base,
                        Self::buf::<Num>(&self.d_dedupe_chunk_dims),
                        Self::buf::<u32>(&self.d_dedupe_chunk_meta),
                        Self::buf::<u64>(&self.d_dedupe_chunk_vc),
                        Self::buf::<u32>(&self.d_dedupe_chunk_traces),
                        Self::buf::<Num>(&dims_h),
                        Self::buf::<u32>(&meta_h),
                        Self::buf::<u64>(&vc_h),
                        Self::buf::<u32>(&traces_h),
                    );
                }
                cumulative += survivors;
                start += chunk_len;
            }
            slice_start = slice_end;
        }

        // Subsequent appends (mid-emission flush) start right after the
        // survivors; the flush-end reset zeroes the counter as usual.
        unsafe {
            k_fill_u32::launch_unchecked(
                &self.client,
                Self::grid_1d(1),
                dim,
                AddressType::U32,
                Self::buf::<u32>(&d_count_h),
                cumulative as u32,
                1usize,
            );
        }
        let fl = self.frontiers[lvl].as_mut().unwrap();
        fl.h_count = cumulative;
        fl.h_upper = cumulative as u64;
        fl.exact = true;
        Ok(cumulative)
    }
}
