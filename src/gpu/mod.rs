mod cache;
mod kernels;
mod launch;
mod matcher;
mod operators;
mod ops;

use cubecl::prelude::*;
use cubecl::server::Handle;

use crate::{
    expr::Expr,
    matcher::Match as _,
    operator::{
        UnaryOp, MAX_BINARY_OP_LEN, MIN_BINARY_OP_LEN, OP_BINARY_INDEX_TABLE, OP_INDEX_PARENS,
        OP_UNARY_INDEX_TABLE,
    },
    params::{
        Matcher, Num, BINARY_OPERATORS, BINARY_OP_META, ERROR_VALUE, GOAL, INPUTS,
        MAX_CACHE_LENGTH, MAX_LENGTH, UNARY_OPERATORS, UNARY_OP_META,
    },
    search::{Cache, HashSetCache},
};

use kernels::*;
use ops::*;

pub use ops::UNROLL_GOAL_ARRAYS;

// -----------------------------------------------------------------------------
// Tuning & Operator-Mask Modes
// -----------------------------------------------------------------------------

const MAX_GRID_X: u32 = 65_535;
const MAX_OP_LEN: usize = MAX_BINARY_OP_LEN + 1;

const DEFAULT_VRAM_BUDGET_MB: usize = 3072;
const MIN_FRONTIER_CAP: usize = 131_072;
const MAX_FRONTIER_CAP: usize = 33_554_432;
const MAX_PRELEAF_FRONTIER_CAP: usize = 67_108_864;
const SWAP_OUTER_INNER_THRESHOLD: usize = 8_192;

const MODE_NONLEAF: usize = 0;
const MODE_LEAF_PRELEAF: usize = 1;
const MODE_LEAF_MAX: usize = 2;
const MODE_BSCAN_PRELEAF: usize = 3;
const MODE_BSCAN_MAX: usize = 4;
const MODE_NONLEAF_PRELEAF: usize = 5;
const NUM_MODES: usize = 6;

fn active_client() -> Result<Client, String> {
    std::panic::catch_unwind(|| cubecl::Device::default().client())
        .map_err(|_| "Failed to initialize CubeCL GPU client".to_string())
}

pub fn check_gpu_supported() -> Result<(), String> {
    if !matches!(std::mem::size_of::<Num>(), 2 | 4 | 8) {
        return Err("Num must be a 16-bit, 32-bit, or 64-bit integer".into());
    }
    if INPUTS.len() > 8 {
        return Err(format!("INPUTS length {} exceeds 8", INPUTS.len()));
    }
    if MAX_LENGTH > 31 {
        return Err(format!("MAX_LENGTH ({MAX_LENGTH}) exceeds 31"));
    }
    if MAX_LENGTH - MAX_CACHE_LENGTH > MAX_GPU_STEPS {
        return Err(format!(
            "MAX_LENGTH - MAX_CACHE_LENGTH ({}) exceeds MAX_GPU_STEPS ({MAX_GPU_STEPS})",
            MAX_LENGTH - MAX_CACHE_LENGTH
        ));
    }
    if BINARY_OPERATORS.len() > MAX_GPU_BIN_OPS {
        return Err(format!(
            "BINARY_OPERATORS count {} exceeds MAX_GPU_BIN_OPS ({MAX_GPU_BIN_OPS})",
            BINARY_OPERATORS.len()
        ));
    }
    if UNARY_OPERATORS.len() > MAX_GPU_UNARY_OPS {
        return Err(format!(
            "UNARY_OPERATORS count {} exceeds MAX_GPU_UNARY_OPS ({MAX_GPU_UNARY_OPS})",
            UNARY_OPERATORS.len()
        ));
    }
    active_client()?;
    Ok(())
}

struct CacheLevelGpu {
    count: usize,
    global_id_base: u32,
    out_dims_base: usize,
    num_buckets: usize,
    num_scan_buckets: usize,
    out0_hash_mask: u32,
    meta: Handle,
    var_counts: Handle,
    bkt_out0: Handle,
    bkt_ranges: Handle,
    scan_bkt_out0: Handle,
    scan_bkt_ranges: Handle,
    out0_hash: Handle,
}

struct FrontierLevelGpu {
    cap: usize,
    flush_threshold: usize,
    trace_base: usize,
    out_dims: Handle,
    meta: Handle,
    var_counts: Handle,
    d_count: Handle,
    h_count: usize,
    h_upper: u64,
}

pub struct GpuSearchContext {
    client: Client,
    goal_is_binary: bool,
    d_goal: Handle,
    dummy_num: Handle,

    bin_op_masks: [[u64; MAX_OP_LEN]; NUM_MODES],
    unary_all_mask: u64,
    unary_leaf_mask: u64,

    cache_levels: Vec<Option<CacheLevelGpu>>,
    all_cache_out_dims: Handle,
    d_cache_lvl_info: Handle,
    flat_cache: Vec<(usize, usize)>,
    level_global_base: Vec<u32>,

    frontiers: Vec<Option<FrontierLevelGpu>>,
    d_frontier_traces: Handle,
    d_trace_bases: Handle,

    d_hash_bloom: Handle,
    bloom_word_mask: u32,
    d_global_hash: Handle,
    global_hash_mask: u32,

    d_matches: Handle,
    d_match_count: Handle,
    d_cand_count: Handle,
}

impl GpuSearchContext {
    pub fn new(cache: &Cache, hashset_cache: &HashSetCache) -> Result<Self, String> {
        let client = active_client()?;

        let goal_is_binary = !Matcher::EXACT_GOAL
            || GOAL
                .iter()
                .all(|&g| g == 0 || g == 1 || ERROR_VALUE == Some(g));

        let mut bin_op_masks = [[0u64; MAX_OP_LEN]; NUM_MODES];
        for mode in 0..NUM_MODES {
            for op_len in 0..MAX_OP_LEN {
                let mut mask = 0u64;
                for (i, op) in BINARY_OPERATORS.iter().enumerate() {
                    if op.name.len() != op_len {
                        continue;
                    }
                    let meta = BINARY_OP_META[i];
                    let is_max = matches!(mode, MODE_LEAF_MAX | MODE_BSCAN_MAX);
                    let is_preleaf = matches!(
                        mode,
                        MODE_LEAF_PRELEAF | MODE_BSCAN_PRELEAF | MODE_NONLEAF_PRELEAF
                    );
                    let is_leaf = bin_is_leaf_at(i, is_max, is_preleaf);
                    let include = match mode {
                        MODE_NONLEAF | MODE_NONLEAF_PRELEAF => !is_leaf,
                        MODE_LEAF_PRELEAF | MODE_LEAF_MAX => {
                            Matcher::EXACT_GOAL
                                && is_leaf
                                && meta.supports_hash_probe
                                && (goal_is_binary || !meta.is_binary_only)
                        }
                        MODE_BSCAN_PRELEAF | MODE_BSCAN_MAX => {
                            is_leaf
                                && (goal_is_binary || !meta.is_binary_only)
                                && (!Matcher::EXACT_GOAL || HAS_ERR || !meta.always_solves_out0)
                        }
                        _ => false,
                    };
                    if include {
                        mask |= 1u64 << i;
                    }
                }
                bin_op_masks[mode][op_len] = mask;
            }
        }

        let mut unary_all_mask = 0u64;
        let mut unary_leaf_mask = 0u64;
        for (i, meta) in UNARY_OP_META.iter().enumerate() {
            unary_all_mask |= 1u64 << i;
            if goal_is_binary || !meta.is_binary_only {
                unary_leaf_mask |= 1u64 << i;
            }
        }

        let d_goal = client.create_from_slice(Num::as_bytes(GOAL));
        let dummy_num = client.empty(std::mem::size_of::<Num>());

        let first_lvl = MAX_CACHE_LENGTH + 1;
        let end_lvl = MAX_LENGTH.saturating_sub(1);

        let mut frontiers: Vec<Option<FrontierLevelGpu>> =
            (0..MAX_GPU_LEVELS).map(|_| None).collect();
        let mut trace_bases = vec![0u32; MAX_GPU_LEVELS];
        let mut total_trace_slots = 1usize;

        if end_lvl > first_lvl {
            let budget_mb: usize = std::env::var("PYSEARCH_VRAM_BUDGET_MB")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(DEFAULT_VRAM_BUDGET_MB);
            let budget = budget_mb.saturating_mul(1024 * 1024);
            let per_item = GOAL_LEN * std::mem::size_of::<Num>()
                + std::mem::size_of::<u32>()
                + std::mem::size_of::<u64>()
                + TRACE_WORDS * std::mem::size_of::<u32>();

            let n_lvls = end_lvl - first_lvl;
            let total_weight: usize = (0..n_lvls).map(|idx| 1usize << idx.min(4)).sum();
            let unit_cap = (budget / (per_item * total_weight)).max(MIN_FRONTIER_CAP);

            for idx in 0..n_lvls {
                let lvl = first_lvl + idx;
                let max_cap = if lvl + 2 == MAX_LENGTH {
                    MAX_PRELEAF_FRONTIER_CAP
                } else {
                    MAX_FRONTIER_CAP
                };
                let cap = (unit_cap * (1usize << idx.min(4))).clamp(MIN_FRONTIER_CAP, max_cap);
                let flush_threshold = if lvl + 2 == MAX_LENGTH {
                    cap - cap / 16
                } else {
                    (cap * 7) / 8
                };
                trace_bases[lvl] = total_trace_slots as u32;
                total_trace_slots += cap;

                frontiers[lvl] = Some(FrontierLevelGpu {
                    cap,
                    flush_threshold,
                    trace_base: trace_bases[lvl] as usize,
                    out_dims: client.empty(GOAL_LEN * cap * std::mem::size_of::<Num>()),
                    meta: client.empty(cap * std::mem::size_of::<u32>()),
                    var_counts: client.empty(cap * std::mem::size_of::<u64>()),
                    d_count: client.create_from_slice(u32::as_bytes(&[0u32])),
                    h_count: 0,
                    h_upper: 0,
                });
            }
        }

        let mut ctx = Self {
            client: client.clone(),
            goal_is_binary,
            d_goal,
            dummy_num,
            bin_op_masks,
            unary_all_mask,
            unary_leaf_mask,
            cache_levels: (0..MAX_GPU_LEVELS).map(|_| None).collect(),
            all_cache_out_dims: client.empty(std::mem::size_of::<Num>()),
            d_cache_lvl_info: client.empty(MAX_GPU_LEVELS * 2 * std::mem::size_of::<u64>()),
            flat_cache: Vec::new(),
            level_global_base: vec![0; MAX_LENGTH + 1],
            frontiers,
            d_frontier_traces: client
                .empty(total_trace_slots * TRACE_WORDS * std::mem::size_of::<u32>()),
            d_trace_bases: client.create_from_slice(u32::as_bytes(&trace_bases)),
            d_hash_bloom: client.empty(std::mem::size_of::<u32>()),
            bloom_word_mask: 0,
            d_global_hash: client.empty(HASH_SLOT_WORDS * std::mem::size_of::<u64>()),
            global_hash_mask: 0,
            d_matches: client.empty(MAX_GPU_MATCHES * MATCH_STRIDE * std::mem::size_of::<u32>()),
            d_match_count: client.create_from_slice(u32::as_bytes(&[0u32])),
            d_cand_count: client.create_from_slice(u32::as_bytes(&[0u32])),
        };

        for lvl in 1..cache.len() {
            ctx.prepare_cache_level_meta(cache, lvl);
        }
        ctx.rebuild_cache_out_dims(cache);
        ctx.upload_global_hash(cache, hashset_cache)?;
        Ok(ctx)
    }

    #[inline]
    fn grid_1d(work_items: u64) -> CubeCount {
        let gx = work_items
            .div_ceil(BLOCK_SIZE as u64)
            .clamp(1, MAX_GRID_X as u64) as u32;
        CubeCount::Static(gx, 1, 1)
    }

    fn read_u32(&self, handle: &Handle) -> Result<u32, String> {
        let bytes = self
            .client
            .read_one(handle.clone())
            .map_err(|e| format!("GPU read_one failed: {e:?}"))?;
        Ok(u32::from_bytes(&bytes)[0])
    }

    fn zero_u32(&self, handle: &Handle) {
        unsafe {
            k_zero_u32::launch_unchecked(
                &self.client,
                CubeCount::Static(1, 1, 1),
                CubeDim::new_1d(1),
                AddressType::U32,
                Self::buf::<u32>(handle),
            );
        }
    }

    fn addr_type_for(&self, handles: &[&Handle]) -> AddressType {
        if handles.iter().any(|h| h.size() > u32::MAX as u64) {
            AddressType::U64
        } else {
            AddressType::U32
        }
    }

    #[inline]
    unsafe fn buf<T: CubeElement>(h: &Handle) -> BufferArg {
        BufferArg::from_raw_parts(h.clone(), h.size() as usize / std::mem::size_of::<T>())
    }

    #[inline]
    fn op_mask(&self, op_len: usize, target_len: usize, want_leaf: bool, bucket_scan: bool) -> u64 {
        let mode = match (
            want_leaf,
            bucket_scan,
            target_len == MAX_LENGTH,
            target_len + 1 == MAX_LENGTH,
        ) {
            (false, _, _, false) => MODE_NONLEAF,
            (false, _, _, true) => MODE_NONLEAF_PRELEAF,
            (true, false, false, _) => MODE_LEAF_PRELEAF,
            (true, false, true, _) => MODE_LEAF_MAX,
            (true, true, false, _) => MODE_BSCAN_PRELEAF,
            (true, true, true, _) => MODE_BSCAN_MAX,
        };
        self.bin_op_masks[mode][op_len]
    }

    #[inline]
    fn has_any_ops(&self, op_len: usize, target_len: usize, want_leaf: bool) -> bool {
        if want_leaf {
            self.op_mask(op_len, target_len, true, false) != 0
                || self.op_mask(op_len, target_len, true, true) != 0
        } else {
            self.op_mask(op_len, target_len, false, false) != 0
        }
    }

    fn is_leaf_parens(len: usize) -> bool {
        len == MAX_LENGTH
            || (len + 1 == MAX_LENGTH
                && (UNARY_OPERATORS.is_empty() || OP_INDEX_PARENS.prec() < UnaryOp::PREC))
    }

    pub(super) fn flush_frontier_level(&mut self, cur_len: usize) -> Result<(), String> {
        if cur_len + 1 >= MAX_LENGTH {
            return Ok(());
        }
        if self.frontiers[cur_len]
            .as_ref()
            .is_none_or(|f| f.h_upper == 0)
        {
            return Ok(());
        }
        self.sync_frontier_count(cur_len)?;
        let count = self.frontiers[cur_len].as_ref().unwrap().h_count;
        if count == 0 {
            self.frontiers[cur_len].as_mut().unwrap().h_upper = 0;
            return Ok(());
        }

        let want_fused_unary = cur_len + 2 == MAX_LENGTH && self.unary_leaf_mask != 0;
        let mut did_unary = false;

        for next_len in (cur_len + 1 + MIN_BINARY_OP_LEN)..=MAX_LENGTH {
            for op_len in 0..MAX_OP_LEN {
                if next_len <= cur_len + op_len {
                    continue;
                }
                let r_len = next_len - cur_len - op_len;
                if r_len < 1 || r_len >= MAX_GPU_LEVELS {
                    continue;
                }
                if self.cache_levels[r_len]
                    .as_ref()
                    .is_none_or(|c| c.count == 0)
                {
                    continue;
                }
                if self.has_any_ops(op_len, next_len, true) {
                    let leaf_mask = self.op_mask(op_len, next_len, true, false);
                    let fuse_now = want_fused_unary && !did_unary && leaf_mask != 0;
                    self.launch_bin_leaf(
                        false, false, cur_len, count, r_len, next_len, op_len, fuse_now,
                    );
                    if fuse_now {
                        did_unary = true;
                    }
                }
                if next_len < MAX_LENGTH && self.has_any_ops(op_len, next_len, false) {
                    self.emit_bin_nonleaf_batched(false, cur_len, count, r_len, next_len, op_len)?;
                }
            }
        }

        if cur_len + 1 <= MAX_LENGTH && !did_unary {
            self.emit_unary_batched(false, cur_len, count, cur_len + 1)?;
        }
        if cur_len + 2 <= MAX_LENGTH && !Self::is_leaf_parens(cur_len + 2) {
            self.emit_parens_batched(false, cur_len, count, cur_len + 2)?;
        }

        // Flush downstream levels before resetting `cur_len` so no downstream
        // frontier retains trace pointers into overwritten slots of `cur_len`.
        for dl in (cur_len + 1)..MAX_LENGTH.saturating_sub(1) {
            self.flush_frontier_level(dl)?;
        }

        self.reset_frontier_count(cur_len);
        Ok(())
    }

    pub fn search_root_len(&mut self, cache: &Cache, n: usize) -> Result<(), String> {
        self.zero_u32(&self.d_match_count);

        for lvl in (MAX_CACHE_LENGTH + 1)..MAX_LENGTH.saturating_sub(1) {
            self.reset_frontier_count(lvl);
        }

        let max_k = n.saturating_sub(MIN_BINARY_OP_LEN);
        for k in 1..max_k {
            if k >= MAX_GPU_LEVELS {
                continue;
            }
            let k_count = self.cache_levels[k].as_ref().map_or(0, |c| c.count);
            if k_count == 0 {
                continue;
            }
            for op_len in 0..MAX_OP_LEN {
                if n <= k + op_len {
                    continue;
                }
                let r_len = n - k - op_len;
                if r_len < 1 || r_len >= MAX_GPU_LEVELS {
                    continue;
                }
                let r_count = self.cache_levels[r_len].as_ref().map_or(0, |c| c.count);
                if r_count == 0 {
                    continue;
                }

                if self.has_any_ops(op_len, n, true) {
                    let swap_oi = k_count < SWAP_OUTER_INNER_THRESHOLD && r_count > k_count;
                    let (outer_lvl, outer_cnt, inner_lvl) = if swap_oi {
                        (r_len, r_count, k)
                    } else {
                        (k, k_count, r_len)
                    };
                    self.launch_bin_leaf(
                        true, swap_oi, outer_lvl, outer_cnt, inner_lvl, n, op_len, false,
                    );
                }
                if n < MAX_LENGTH && self.has_any_ops(op_len, n, false) {
                    self.emit_bin_nonleaf_batched(true, k, k_count, r_len, n, op_len)?;
                }
            }
        }

        if n >= 4 && !Self::is_leaf_parens(n) && n - 2 < MAX_GPU_LEVELS {
            let cnt = self.cache_levels[n - 2].as_ref().map_or(0, |c| c.count);
            self.emit_parens_batched(true, n - 2, cnt, n)?;
        }
        if n >= 2 && n - 1 < MAX_GPU_LEVELS {
            let cnt = self.cache_levels[n - 1].as_ref().map_or(0, |c| c.count);
            self.emit_unary_batched(true, n - 1, cnt, n)?;
        }

        for lvl in n..MAX_LENGTH.saturating_sub(1) {
            self.flush_frontier_level(lvl)?;
        }

        let match_count = self.read_u32(&self.d_match_count)? as usize;
        if match_count == 0 {
            return Ok(());
        }
        if match_count > MAX_GPU_MATCHES {
            eprintln!("Warning: GPU found {match_count} matches at root length {n}, truncated to {MAX_GPU_MATCHES}");
        }

        let bytes = self
            .client
            .read_one(self.d_matches.clone())
            .map_err(|e| format!("GPU read_one failed: {e:?}"))?;
        let raw_matches = u32::from_bytes(&bytes);
        let count = match_count.min(MAX_GPU_MATCHES);
        for s in 0..count {
            self.reconstruct_and_print(
                cache,
                &raw_matches[s * MATCH_STRIDE..(s + 1) * MATCH_STRIDE],
            );
        }
        Ok(())
    }

    fn get_cached<'a>(&self, cache: &'a Cache, global_id: u32) -> &'a Expr {
        let (lvl, idx) = self.flat_cache[global_id as usize];
        &cache[lvl].exprs[idx]
    }

    fn reconstruct_and_print(&self, cache: &Cache, m: &[u32]) {
        let num_steps = (m[0] & 0xFF) as usize;
        let root_kind = ((m[0] >> 8) & 0xFF) as u8;
        let root_op_idx = ((m[0] >> 16) & 0xFF) as u8;
        let root_l = m[1];
        let root_r = m[2];

        let mut nodes: Vec<Expr> = Vec::with_capacity(num_steps + 1);
        let root_expr = match root_kind {
            KIND_ROOT_BIN => {
                let el = self.get_cached(cache, root_l);
                let er = self.get_cached(cache, root_r);
                let Some(op) = find_binary_op_by_raw(root_op_idx) else {
                    return;
                };
                let Some(output) = op.vec_apply(el.output.clone(), &er.output) else {
                    return;
                };
                let mut vc = el.var_count;
                for (a, b) in vc.iter_mut().zip(er.var_count.iter()) {
                    *a += *b;
                }
                Expr::bin(
                    el.into(),
                    er.into(),
                    op_index_from_raw(root_op_idx),
                    vc,
                    output,
                )
            }
            KIND_ROOT_UNARY => {
                let er = self.get_cached(cache, root_r);
                let Some(op) = find_unary_op_by_raw(root_op_idx) else {
                    return;
                };
                Expr::unary(
                    er,
                    op_index_from_raw(root_op_idx),
                    op.vec_apply(er.output.clone()),
                )
            }
            KIND_ROOT_PARENS => Expr::parens(self.get_cached(cache, root_r)),
            _ => return,
        };
        nodes.push(root_expr);

        for s in (0..num_steps).rev() {
            let word = m[MATCH_HEADER_WORDS + s * MATCH_STEP_WORDS];
            let cached_id = m[MATCH_HEADER_WORDS + s * MATCH_STEP_WORDS + 1];
            let kind = (word & 0xFF) as u8;
            let op_idx = ((word >> 8) & 0xFF) as u8;
            let prev: &Expr = &nodes[nodes.len() - 1];

            let next_expr = match kind {
                KIND_STEP_BIN_R => {
                    let er = self.get_cached(cache, cached_id);
                    let Some(op) = find_binary_op_by_raw(op_idx) else {
                        return;
                    };
                    let Some(output) = op.vec_apply(prev.output.clone(), &er.output) else {
                        return;
                    };
                    let mut vc = prev.var_count;
                    for (a, b) in vc.iter_mut().zip(er.var_count.iter()) {
                        *a += *b;
                    }
                    Expr::bin(
                        prev.into(),
                        er.into(),
                        op_index_from_raw(op_idx),
                        vc,
                        output,
                    )
                }
                KIND_STEP_BIN_L => {
                    let el = self.get_cached(cache, cached_id);
                    let Some(op) = find_binary_op_by_raw(op_idx) else {
                        return;
                    };
                    let Some(output) = op.vec_apply(el.output.clone(), &prev.output) else {
                        return;
                    };
                    let mut vc = el.var_count;
                    for (a, b) in vc.iter_mut().zip(prev.var_count.iter()) {
                        *a += *b;
                    }
                    Expr::bin(
                        el.into(),
                        prev.into(),
                        op_index_from_raw(op_idx),
                        vc,
                        output,
                    )
                }
                KIND_STEP_UNARY => {
                    let Some(op) = find_unary_op_by_raw(op_idx) else {
                        return;
                    };
                    Expr::unary(
                        prev,
                        op_index_from_raw(op_idx),
                        op.vec_apply(prev.output.clone()),
                    )
                }
                KIND_STEP_PARENS => Expr::parens(prev),
                _ => return,
            };
            nodes.push(next_expr);
        }

        let final_expr = &nodes[nodes.len() - 1];
        let uses_required_vars = final_expr
            .var_count
            .iter()
            .zip(INPUTS.iter())
            .all(|(&c, i)| c >= i.min_uses && c <= i.max_uses);
        if uses_required_vars && Matcher::match_all(final_expr) {
            println!("{final_expr}");
        }
    }
}

fn op_index_from_raw(raw: u8) -> crate::operator::OpIndex {
    crate::operator::OpIndex::new(raw as usize)
}

fn find_binary_op_by_raw(raw: u8) -> Option<&'static crate::operator::BinaryOp> {
    OP_BINARY_INDEX_TABLE
        .iter()
        .position(|op| op.raw() == raw)
        .map(|i| &BINARY_OPERATORS[i])
}

fn find_unary_op_by_raw(raw: u8) -> Option<&'static UnaryOp> {
    OP_UNARY_INDEX_TABLE
        .iter()
        .position(|op| op.raw() == raw)
        .map(|i| &UNARY_OPERATORS[i])
}
