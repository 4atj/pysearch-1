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
        MAX_CACHE_LENGTH, MAX_LENGTH, MIN_FUSED_LVL, UNARY_OPERATORS, UNARY_OP_META,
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
const DEFAULT_VRAM_PCT: u128 = 90;
const HARD_VRAM_PCT: u128 = 96;
const POOL_PACKING_PCT: u64 = 96;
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
    if MAX_CACHE_LENGTH == 0 || MAX_CACHE_LENGTH >= MAX_LENGTH {
        return Err(format!(
            "MAX_CACHE_LENGTH ({MAX_CACHE_LENGTH}) must be in 1..MAX_LENGTH ({MAX_LENGTH})"
        ));
    }
    if MAX_LENGTH - MAX_CACHE_LENGTH > MAX_GPU_STEPS {
        return Err(format!(
            "MAX_LENGTH - MAX_CACHE_LENGTH ({}) exceeds MAX_GPU_STEPS ({MAX_GPU_STEPS})",
            MAX_LENGTH - MAX_CACHE_LENGTH
        ));
    }
    if GLOBAL_HASH_DEDUPE_MAX_LVL > MAX_LENGTH {
        return Err(format!(
            "GLOBAL_HASH_DEDUPE_MAX_LVL ({GLOBAL_HASH_DEDUPE_MAX_LVL}) must be at most MAX_LENGTH ({MAX_LENGTH})"
        ));
    }
    if MIN_FUSED_LVL <= FRONTIER_DEDUPE_MAX_LVL {
        return Err(format!(
            "MIN_FUSED_LVL ({MIN_FUSED_LVL}) must be greater than FRONTIER_DEDUPE_MAX_LVL ({FRONTIER_DEDUPE_MAX_LVL})"
        ));
    }
    if MIN_FUSED_LVL > MAX_LENGTH {
        return Err(format!(
            "MIN_FUSED_LVL ({MIN_FUSED_LVL}) must be at most MAX_LENGTH ({MAX_LENGTH})"
        ));
    }
    if MIN_FUSED_LVL <= MAX_LENGTH.saturating_sub(2) {
        if MAX_LENGTH < 4 {
            return Err(format!(
                "Fused tail requires MAX_LENGTH >= 4 (got {MAX_LENGTH}); raise MIN_FUSED_LVL above MAX_LENGTH - 2 to disable it"
            ));
        }
        if MIN_FUSED_LVL < MAX_LENGTH - 3 {
            return Err(format!(
                "MIN_FUSED_LVL ({MIN_FUSED_LVL}) must be at least MAX_LENGTH - 3 ({}) when the fused tail is enabled",
                MAX_LENGTH - 3
            ));
        }
        if MAX_CACHE_LENGTH < 2 {
            return Err(format!(
                "Fused tail requires MAX_CACHE_LENGTH >= 2 (got {MAX_CACHE_LENGTH})"
            ));
        }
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
    // True iff h_count == h_upper == device-side count, i.e. no emit
    // batch has been enqueued since the last sync/reset/alloc. Emit
    // increments are worst-case (direct) or can_apply counts (count
    // path, which overcounts actual emits), so any emit clears it.
    // While exact, sync_frontier_count readbacks are redundant.
    exact: bool,
}

pub struct GpuSearchContext {
    client: Client,
    goal_is_binary: bool,
    d_goal: Handle,
    d_inputs: Handle,
    dummy_num: Handle,

    bin_op_masks: [[u64; MAX_OP_LEN]; NUM_MODES],
    unary_all_mask: u64,
    unary_leaf_mask: u64,

    cache_levels: Vec<Option<CacheLevelGpu>>,
    all_cache_out_dims: Handle,
    d_cache_lvl_info: Handle,
    flat_cache: Vec<(usize, usize)>,

    frontiers: Vec<Option<FrontierLevelGpu>>,
    d_frontier_traces: Handle,
    d_trace_bases: Handle,
    d_local_trace_bases: Handle,

    d_hash_bloom: Handle,
    bloom_word_mask: u32,
    d_global_hash: Handle,
    global_hash_mask: u32,

    d_matches: Handle,
    d_match_count: Handle,
    d_cand_count: Handle,
    // Within-frontier dedupe scratch, allocated lazily (grow-only) by
    // `ensure_dedupe_scratch`: mark table (owner_idx+1 slots, 0 = empty),
    // one key-slot index per item (DEDUPE_NO_SLOT if unclaimed) consumed
    // during compaction, fixed-size compaction chunk buffers, and the
    // single-word survivor counter read back per chunk.
    dedupe_enabled: bool,
    d_dedupe_table: Handle,
    dedupe_table_len: usize,
    d_dedupe_slots: Handle,
    dedupe_slots_len: usize,
    d_dedupe_out: Handle,
    d_dedupe_chunk_dims: Handle,
    d_dedupe_chunk_meta: Handle,
    d_dedupe_chunk_vc: Handle,
    d_dedupe_chunk_traces: Handle,
}

impl GpuSearchContext {
    fn probe_buffer_handle(client: &Client, handle: &Handle) -> bool {
        let bytes = handle.size();
        if bytes < std::mem::size_of::<u32>() as u64 {
            return false;
        }
        let n_u32 = (bytes as usize) / std::mem::size_of::<u32>();
        let last_idx = n_u32.saturating_sub(1);
        let addr = if bytes > u32::MAX as u64 {
            AddressType::U64
        } else {
            AddressType::U32
        };

        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let ack = client.create_from_slice(u32::as_bytes(&[0u32]));
            unsafe {
                k_probe_buf::launch_unchecked(
                    client,
                    CubeCount::Static(1, 1, 1),
                    CubeDim::new_1d(1),
                    addr,
                    BufferArg::from_raw_parts(handle.clone(), n_u32),
                    last_idx,
                    BufferArg::from_raw_parts(ack.clone(), 1),
                );
            }
            match client.read_one(ack) {
                Ok(out) => u32::from_bytes(&out).first().copied() == Some(1),
                Err(_) => false,
            }
        }))
        .unwrap_or(false)
    }

    // No upfront VRAM probing: allocation failure is handled in `new` by
    // retrying with a halved single-buffer limit / shrunk budget.

    fn static_vram_bytes(&self) -> u64 {
        let mut total = self.d_goal.size()
            + self.d_inputs.size()
            + self.dummy_num.size()
            + self.all_cache_out_dims.size()
            + self.d_cache_lvl_info.size()
            + self.d_trace_bases.size()
            + self.d_local_trace_bases.size()
            + self.d_hash_bloom.size()
            + self.d_global_hash.size()
            + self.d_matches.size()
            + self.d_match_count.size()
            + self.d_cand_count.size()
            + self.d_dedupe_table.size()
            + self.d_dedupe_slots.size()
            + self.d_dedupe_out.size()
            + self.d_dedupe_chunk_dims.size()
            + self.d_dedupe_chunk_meta.size()
            + self.d_dedupe_chunk_vc.size()
            + self.d_dedupe_chunk_traces.size();

        for cl in self.cache_levels.iter().flatten() {
            total += cl.meta.size()
                + cl.var_counts.size()
                + cl.bkt_out0.size()
                + cl.bkt_ranges.size()
                + cl.scan_bkt_out0.size()
                + cl.scan_bkt_ranges.size()
                + cl.out0_hash.size();
        }
        total
    }

    fn reserved_vram_bytes(&self) -> u64 {
        let pool_reserved = self
            .client
            .memory_report(cubecl::MemoryScope::Device)
            .usage()
            .bytes_reserved as u64;
        pool_reserved.max(self.static_vram_bytes())
    }

    fn first_lvl_max_items(&self, first_lvl: usize) -> u64 {
        let mut total = 0u64;
        let max_k = first_lvl.saturating_sub(MIN_BINARY_OP_LEN);
        for k in 1..max_k {
            let k_cnt = self
                .cache_levels
                .get(k)
                .and_then(|c| c.as_ref())
                .map_or(0, |c| c.count) as u64;
            if k_cnt == 0 {
                continue;
            }
            for op_len in 0..MAX_OP_LEN {
                if first_lvl <= k + op_len {
                    continue;
                }
                let r_len = first_lvl - k - op_len;
                if r_len < 1 || r_len >= MAX_GPU_LEVELS {
                    continue;
                }
                let r_cnt = self.cache_levels[r_len].as_ref().map_or(0, |c| c.count) as u64;
                if r_cnt == 0 {
                    continue;
                }
                let n_ops = self.op_mask(op_len, first_lvl, false, false).count_ones() as u64;
                total = total.saturating_add(k_cnt.saturating_mul(r_cnt).saturating_mul(n_ops));
            }
        }
        if first_lvl >= 4 && !Self::is_leaf_parens(first_lvl) && first_lvl - 2 < MAX_GPU_LEVELS {
            let cnt = self.cache_levels[first_lvl - 2]
                .as_ref()
                .map_or(0, |c| c.count) as u64;
            total = total.saturating_add(cnt);
        }
        if first_lvl >= 2 && first_lvl + 1 < MAX_LENGTH && first_lvl - 1 < MAX_GPU_LEVELS {
            let cnt = self.cache_levels[first_lvl - 1]
                .as_ref()
                .map_or(0, |c| c.count) as u64;
            let n_u = self.unary_all_mask.count_ones() as u64;
            total = total.saturating_add(cnt.saturating_mul(n_u));
        }
        total
    }

    // Raise caps[idx] to `want`, funded by deeper levels first
    // (deepest donor first). Donors keep `desired_floor` on the first
    // pass, then a single block; if both passes cannot fund `want`, the
    // raise is reduced accordingly.
    fn raise_cap(
        caps: &mut [usize],
        upper: &[usize],
        idx: usize,
        want: usize,
        desired_floor: usize,
    ) {
        if caps[idx] >= want {
            return;
        }
        let mut need = want - caps[idx];
        caps[idx] = want;
        for keep_floor in [desired_floor, BLOCK_SIZE] {
            if need == 0 {
                break;
            }
            for i in (idx + 1..caps.len()).rev() {
                if need == 0 {
                    break;
                }
                let keep = keep_floor.min(upper[i]);
                let take = caps[i].saturating_sub(keep).min(need);
                caps[i] -= take;
                need -= take;
            }
        }
        caps[idx] -= need;
    }

    fn plan_frontier_caps(
        n_lvls: usize,
        frontier_budget: u64,
        max_single_buf_bytes: u64,
        first_lvl_upper: u64,
        cache_growth: f64,
    ) -> Result<Vec<usize>, String> {
        let per_item_out_dims = (GOAL_LEN * std::mem::size_of::<Num>()) as u64;
        let per_item_level = per_item_out_dims
            + std::mem::size_of::<u32>() as u64
            + std::mem::size_of::<u64>() as u64;
        let per_item_traces = (TRACE_WORDS * std::mem::size_of::<u32>()) as u64;
        let per_item_total = per_item_level + per_item_traces;

        let max_slots_by_vram = frontier_budget.saturating_sub(per_item_traces) / per_item_total;
        let max_slots_by_trace_buf = (max_single_buf_bytes / per_item_traces)
            .saturating_sub(1)
            .min((u32::MAX as u64).saturating_sub(1));

        let max_buf_per_item = per_item_out_dims.max(std::mem::size_of::<u64>() as u64);
        // Keep the largest per-level buffer (out_dims) inside the 32-bit
        // address range: buffers above u32::MAX bytes need 64-bit
        // addressing, which the frontier probe/bind path does not accept.
        let max_cap_per_lvl = (max_single_buf_bytes / max_buf_per_item)
            .min((u32::MAX as u64) / max_buf_per_item)
            .min((u32::MAX as u64) / 2)
            .min(usize::MAX as u64) as usize;

        if max_cap_per_lvl < BLOCK_SIZE {
            return Err("max_single_buf_bytes is too small for a single frontier block".into());
        }

        let total_slots = max_slots_by_vram
            .min(max_slots_by_trace_buf)
            .min((n_lvls as u64).saturating_mul(max_cap_per_lvl as u64))
            .min(usize::MAX as u64) as usize;

        if total_slots < n_lvls * BLOCK_SIZE {
            return Err(format!(
                "Insufficient VRAM budget for {n_lvls} frontier levels ({frontier_budget} bytes available)"
            ));
        }

        let mut upper = vec![max_cap_per_lvl; n_lvls];
        let first_need = ((first_lvl_upper.saturating_mul(17) / 16).saturating_add(2048))
            .max(BLOCK_SIZE as u64)
            .min(max_cap_per_lvl as u64) as usize;
        upper[0] = upper[0].min(first_need);

        let desired_floor = (total_slots / (n_lvls * 4)).clamp(BLOCK_SIZE, 262_144);
        let mut caps: Vec<usize> = (0..n_lvls).map(|i| desired_floor.min(upper[i])).collect();
        let mut remaining = total_slots.saturating_sub(caps.iter().sum::<usize>());

        // Geometric weights from the host cache's growth rate
        // (successive-level count ratios, computed by the caller):
        // deeper frontiers hold exponentially more raw expressions,
        // so caps grow by that factor per level. Only the ratio
        // between successive weights matters (the loop below
        // normalizes by total active weight). The first level gets
        // no worst-case raise (see the guarantee comment below); its
        // upper bound above still caps it at first_need.
        let weights: Vec<f64> = (0..n_lvls).map(|i| cache_growth.powi(i as i32)).collect();
        while remaining > 0 {
            let active_weight: f64 = (0..n_lvls)
                .filter(|&i| caps[i] < upper[i])
                .map(|i| weights[i])
                .sum();
            if active_weight <= 0.0 {
                break;
            }
            let mut added_any = 0usize;
            let snapshot = remaining;
            for i in 0..n_lvls {
                if caps[i] >= upper[i] {
                    continue;
                }
                let share = ((snapshot as f64) * (weights[i] / active_weight)).floor() as usize;
                let add = share.min(upper[i] - caps[i]).min(remaining);
                caps[i] += add;
                remaining -= add;
                added_any += add;
            }
            if added_any == 0 {
                for i in (0..n_lvls).rev() {
                    if remaining == 0 {
                        break;
                    }
                    if caps[i] < upper[i] {
                        let add = (upper[i] - caps[i]).min(remaining);
                        caps[i] += add;
                        remaining -= add;
                    }
                }
                break;
            }
        }

        // Guarantee funded by the deepest levels first (see raise_cap):
        // the second frontier gets at least min(total/20, 16.7M)
        // (capped by its upper bound). The first frontier gets no
        // worst-case raise: host emit batches are sized by free slots
        // (ensure_frontier_space), so a measured-size cap stays
        // correct, and its upper bound above still caps it at
        // first_need.
        if n_lvls >= 2 {
            let lvl1_need = (total_slots / 20)
                .min(DEDUPE_SLICE_ITEMS)
                .max(BLOCK_SIZE)
                .min(upper[1]);
            Self::raise_cap(&mut caps, &upper, 1, lvl1_need, desired_floor);
        }

        for (i, c) in caps.iter_mut().enumerate() {
            let aligned = (*c / BLOCK_SIZE) * BLOCK_SIZE;
            *c = aligned.max(BLOCK_SIZE.min(upper[i]));
        }
        Ok(caps)
    }

    fn release_frontiers(&mut self) {
        for fl in &mut self.frontiers {
            *fl = None;
        }
        self.d_frontier_traces = self.dummy_num.clone();
        self.d_trace_bases = self.dummy_num.clone();
        let _ = self.client.memory_cleanup();
    }

    fn try_allocate_frontiers(
        &mut self,
        first_lvl: usize,
        caps: &[usize],
        hard_vram_ceiling: u64,
    ) -> Result<(), String> {
        let mut trace_bases = vec![0u32; MAX_GPU_LEVELS];
        let mut total_trace_slots = 1usize;

        for (idx, &cap) in caps.iter().enumerate() {
            let lvl = first_lvl + idx;
            let tail_reserve = (cap / 16).clamp(1, 2_097_152).min(cap / 2);
            let flush_threshold = cap.saturating_sub(tail_reserve).max(1);

            trace_bases[lvl] = total_trace_slots as u32;
            total_trace_slots += cap;

            let alloc_res =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| FrontierLevelGpu {
                    cap,
                    flush_threshold,
                    trace_base: trace_bases[lvl] as usize,
                    out_dims: self
                        .client
                        .empty(GOAL_LEN * cap * std::mem::size_of::<Num>()),
                    meta: self.client.empty(cap * std::mem::size_of::<u32>()),
                    var_counts: self.client.empty(cap * std::mem::size_of::<u64>()),
                    d_count: self.client.create_from_slice(u32::as_bytes(&[0u32])),
                    h_count: 0,
                    h_upper: 0,
                    exact: true,
                }));
            match alloc_res {
                Ok(fl) => self.frontiers[lvl] = Some(fl),
                Err(_) => return Err("Frontier buffer allocation panicked (OOM)".into()),
            }
        }

        let traces_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let traces = self
                .client
                .empty(total_trace_slots * TRACE_WORDS * std::mem::size_of::<u32>());
            let bases = self.client.create_from_slice(u32::as_bytes(&trace_bases));
            (traces, bases)
        }));
        match traces_res {
            Ok((traces, bases)) => {
                self.d_frontier_traces = traces;
                self.d_trace_bases = bases;
            }
            Err(_) => return Err("Frontier trace buffer allocation panicked (OOM)".into()),
        }

        if !Self::probe_buffer_handle(&self.client, &self.d_frontier_traces) {
            return Err("Failed to bind/probe d_frontier_traces".into());
        }
        if let Some(largest_out) = self
            .frontiers
            .iter()
            .flatten()
            .max_by_key(|fl| fl.out_dims.size())
            .map(|fl| fl.out_dims.clone())
        {
            if !Self::probe_buffer_handle(&self.client, &largest_out) {
                return Err("Failed to bind/probe frontier out_dims buffer".into());
            }
        }

        let reserved = self
            .client
            .memory_report(cubecl::MemoryScope::Device)
            .usage()
            .bytes_reserved as u64;
        if reserved > hard_vram_ceiling {
            return Err(format!(
                "Reserved VRAM ({} MiB) exceeded safety ceiling ({} MiB)",
                reserved / (1024 * 1024),
                hard_vram_ceiling / (1024 * 1024),
            ));
        }

        Ok(())
    }

    pub fn new(cache: &Cache, hashset_cache: &HashSetCache) -> Result<Self, String> {
        let client = active_client()?;

        let client_props = client.properties();
        let dev_max = client_props.memory.max_memory().filter(|&m| m > 0);
        let max_page_size = client_props.memory.max_page_size;
        let max_page_limit = if max_page_size > 0 {
            // Leave headroom below the pool's single-allocation page limit:
            // allocating exactly at the limit can fail bind/probe on CUDA.
            max_page_size.saturating_sub(max_page_size / 8)
        } else {
            u64::MAX
        };

        let user_limit = std::env::var("PYSEARCH_VRAM_BUDGET_MB")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&mb| mb > 0)
            .map(|mb| mb.saturating_mul(1024 * 1024));

        let target_vram_budget = match (user_limit, dev_max) {
            (Some(u), Some(d)) => u.min(d),
            (Some(u), None) => u,
            (None, Some(d)) => {
                let pct_budget = (d as u128 * DEFAULT_VRAM_PCT / 100) as u64;
                if d > 2 * 1024 * 1024 * 1024 {
                    pct_budget.min(d)
                } else {
                    (d as u128 * 85 / 100) as u64
                }
            }
            (None, None) => {
                return Err(
                    "Device does not report max_memory; set PYSEARCH_VRAM_BUDGET_MB".into(),
                );
            }
        };

        let hard_vram_ceiling = match (user_limit, dev_max) {
            (Some(u), Some(d)) => u.min(d),
            (Some(u), None) => u,
            (None, Some(d)) => (d as u128 * HARD_VRAM_PCT / 100) as u64,
            (None, None) => target_vram_budget,
        };

        let max_single_buf_bytes = target_vram_budget.min(max_page_limit);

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
                            GPU_BUCKETING
                                && Matcher::EXACT_GOAL
                                && is_leaf
                                && meta.supports_hash_probe
                                && (goal_is_binary || !meta.is_binary_only)
                        }
                        MODE_BSCAN_PRELEAF | MODE_BSCAN_MAX => {
                            is_leaf
                                && (goal_is_binary || !meta.is_binary_only)
                                && (!GPU_BUCKETING
                                    || !Matcher::EXACT_GOAL
                                    || HAS_ERR
                                    || !meta.always_solves_out0)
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

        // Kill switch for flush dedupe (debugging): on by default;
        // `PYSEARCH_GPU_DEDUPE=0` (also false/off/no) disables it.
        let dedupe_enabled = std::env::var("PYSEARCH_GPU_DEDUPE")
            .map(|v| {
                !matches!(
                    v.trim().to_ascii_lowercase().as_str(),
                    "0" | "false" | "off" | "no"
                )
            })
            .unwrap_or(true);

        let d_goal = client.create_from_slice(Num::as_bytes(GOAL));
        let flat_inputs: Vec<Num> = INPUTS
            .iter()
            .flat_map(|inp| inp.vec.iter().copied())
            .collect();
        let d_inputs = client.create_from_slice(Num::as_bytes(&flat_inputs));
        let dummy_num = client.empty(std::mem::size_of::<Num>());
        let trace_bases = vec![0u32; MAX_GPU_LEVELS];
        let mut local_trace_bases = vec![0u32; MAX_GPU_LEVELS];
        for lvl in (MAX_CACHE_LENGTH + 1)..MAX_LENGTH {
            local_trace_bases[lvl] = (lvl - (MAX_CACHE_LENGTH + 1)) as u32;
        }

        let mut ctx = Self {
            client: client.clone(),
            goal_is_binary,
            d_goal,
            d_inputs,
            dummy_num: dummy_num.clone(),
            bin_op_masks,
            unary_all_mask,
            unary_leaf_mask,
            cache_levels: (0..MAX_GPU_LEVELS).map(|_| None).collect(),
            all_cache_out_dims: dummy_num.clone(),
            d_cache_lvl_info: dummy_num.clone(),
            flat_cache: Vec::new(),
            frontiers: (0..MAX_GPU_LEVELS).map(|_| None).collect(),
            d_frontier_traces: client.empty(TRACE_WORDS * std::mem::size_of::<u32>()),
            d_trace_bases: client.create_from_slice(u32::as_bytes(&trace_bases)),
            d_local_trace_bases: client.create_from_slice(u32::as_bytes(&local_trace_bases)),
            d_hash_bloom: dummy_num.clone(),
            bloom_word_mask: 0,
            d_global_hash: dummy_num.clone(),
            global_hash_mask: 0,
            d_matches: client.empty(MAX_GPU_MATCHES * MATCH_STRIDE * std::mem::size_of::<u32>()),
            d_match_count: client.create_from_slice(u32::as_bytes(&[0u32])),
            d_cand_count: client.create_from_slice(u32::as_bytes(&[0u32])),
            dedupe_enabled,
            d_dedupe_table: dummy_num.clone(),
            dedupe_table_len: 0,
            d_dedupe_slots: dummy_num.clone(),
            dedupe_slots_len: 0,
            d_dedupe_out: client.create_from_slice(u32::as_bytes(&[0u32])),
            d_dedupe_chunk_dims: dummy_num.clone(),
            d_dedupe_chunk_meta: dummy_num.clone(),
            d_dedupe_chunk_vc: dummy_num.clone(),
            d_dedupe_chunk_traces: dummy_num.clone(),
        };

        for lvl in 1..cache.len() {
            ctx.prepare_cache_level_meta(cache, lvl);
        }
        ctx.rebuild_cache_out_dims(cache);
        ctx.upload_global_hash(cache, hashset_cache)?;

        let _ = ctx.read_u32(&ctx.d_match_count)?;
        let _ = ctx.client.memory_cleanup();

        let first_lvl = MAX_CACHE_LENGTH + 1;
        let end_lvl = MAX_LENGTH.saturating_sub(1);
        // Keep resident frontier slots through end_lvl - 1: root unary and
        // parens results at fused levels still use them before flushing, while
        // fused binary/unary/parens emissions from lower levels bypass them.
        let n_lvls = end_lvl.saturating_sub(first_lvl);
        if n_lvls > 0 {
            let static_reserved = ctx.reserved_vram_bytes();
            let first_upper = ctx.first_lvl_max_items(first_lvl);
            // Cache growth rate for the frontier distribution:
            // geometric mean of successive host-cache level count ratios,
            // clamped to a sane range (low levels are literal-dominated
            // and can spike); defaults to 2.0 when no ratio is available.
            let cache_growth = {
                let mut log_sum = 0.0f64;
                let mut n_ratios = 0usize;
                for w in cache.windows(2) {
                    let (prev, cur) = (w[0].exprs.len(), w[1].exprs.len());
                    if prev > 0 && cur > 0 {
                        log_sum += (cur as f64 / prev as f64).ln();
                        n_ratios += 1;
                    }
                }
                if n_ratios > 0 {
                    (log_sum / n_ratios as f64).exp().clamp(1.5, 3.0)
                } else {
                    2.0
                }
            };

            let mut avail_budget = target_vram_budget.saturating_sub(static_reserved);
            let mut buf_limit = max_single_buf_bytes;
            let mut last_err = String::new();

            for _attempt in 0..8 {
                let planned_budget = avail_budget * POOL_PACKING_PCT / 100;
                let caps = match Self::plan_frontier_caps(
                    n_lvls,
                    planned_budget,
                    buf_limit,
                    first_upper,
                    cache_growth,
                ) {
                    Ok(c) => c,
                    Err(e) => {
                        last_err = e;
                        break;
                    }
                };

                match ctx.try_allocate_frontiers(first_lvl, &caps, hard_vram_ceiling) {
                    Ok(()) => {
                        last_err.clear();
                        break;
                    }
                    Err(e) => {
                        last_err = e;
                        ctx.release_frontiers();
                        let is_vram_ceiling = last_err.contains("safety ceiling");
                        // Planner caps single buffers to the device page size,
                        // so a probe failure here means aggregate pressure, not
                        // an oversized buffer: shrink the budget, not buf_limit.
                        let is_probe = last_err.starts_with("Failed to bind/probe");
                        avail_budget = avail_budget * 85 / 100;
                        if !is_vram_ceiling && !is_probe && buf_limit > 128 * 1024 * 1024 {
                            buf_limit = (buf_limit / 2).max(128 * 1024 * 1024);
                        }
                    }
                }
            }

            if !last_err.is_empty() {
                return Err(last_err);
            }
        }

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

    fn is_fused_target_len(len: usize) -> bool {
        if MAX_LENGTH < 4 {
            return false;
        }
        let first = MAX_LENGTH - 3;
        let last = MAX_LENGTH - 2;
        (MIN_FUSED_LVL <= first && len == first) || (MIN_FUSED_LVL <= last && len == last)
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
        // Skip the readback when exact: h_count already equals the
        // device count (maintained == h_upper in exact states).
        if !self.frontiers[cur_len].as_ref().unwrap().exact {
            self.sync_frontier_count(cur_len)?;
        }
        let count = self.frontiers[cur_len].as_ref().unwrap().h_count;
        if count == 0 {
            self.frontiers[cur_len].as_mut().unwrap().h_upper = 0;
            return Ok(());
        }

        // Dedupe in place here: no live downstream item references this
        // level's slots yet (downstream items are created only by the
        // flushes below; earlier batches were flushed and reset), and
        // matches recorded earlier are already materialised in
        // `d_matches`. No-op when disabled/out of range.
        let count = self.dedupe_frontier_level(cur_len, count)?;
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
                        false, false, cur_len, count, r_len, next_len, op_len, fuse_now, false,
                    );
                    if fuse_now {
                        did_unary = true;
                    }
                }
                if next_len < MAX_LENGTH && self.has_any_ops(op_len, next_len, false) {
                    if Self::is_fused_target_len(next_len) {
                        self.fused_bin_nonroot_batched(cur_len, count, r_len, next_len, op_len);
                    } else {
                        self.emit_bin_nonleaf_batched(
                            false, cur_len, count, r_len, next_len, op_len,
                        )?;
                    }
                }
            }
        }

        if cur_len + 1 <= MAX_LENGTH && !did_unary {
            let target_len = cur_len + 1;
            if Self::is_fused_target_len(target_len) {
                self.fused_unary(cur_len, count, target_len);
            } else {
                self.emit_unary_batched(false, cur_len, count, target_len)?;
            }
        }
        if cur_len + 2 <= MAX_LENGTH && !Self::is_leaf_parens(cur_len + 2) {
            let target_len = cur_len + 2;
            if Self::is_fused_target_len(target_len) {
                self.fused_parens(cur_len, count, target_len);
            } else {
                self.emit_parens_batched(false, cur_len, count, target_len)?;
            }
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
                    // The mirror split (k2 = r_len, r2 = k) traverses the
                    // same unordered pair. When both iterations choose the
                    // same (outer, inner) levels (the common case: the
                    // swap rule puts the larger-count level outer), one
                    // both-directions leaf launch from the k < r_len
                    // iteration covers both splits — the directions differ
                    // only in the direction flag — and the mirror skips
                    // only its leaf launch (its nonleaf emit is unaffected).
                    // Singleton splits and unequal large pairs keep the
                    // single-direction launch.
                    let p_swap = r_count < SWAP_OUTER_INNER_THRESHOLD && k_count > r_count;
                    let (p_outer, p_inner) = if p_swap { (k, r_len) } else { (r_len, k) };
                    let mergeable = k != r_len && p_outer == outer_lvl && p_inner == inner_lvl;
                    if !(mergeable && k > r_len) {
                        self.launch_bin_leaf(
                            true,
                            swap_oi,
                            outer_lvl,
                            outer_cnt,
                            inner_lvl,
                            n,
                            op_len,
                            false,
                            mergeable && k < r_len,
                        );
                    }
                }
                if n < MAX_LENGTH && self.has_any_ops(op_len, n, false) {
                    if Self::is_fused_target_len(n) {
                        self.fused_bin_root(k, r_len, n, op_len);
                    } else {
                        self.emit_bin_nonleaf_batched(true, k, k_count, r_len, n, op_len)?;
                    }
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

impl Drop for GpuSearchContext {
    fn drop(&mut self) {
        self.release_frontiers();
        self.cache_levels.clear();
        self.all_cache_out_dims = self.dummy_num.clone();
        self.d_cache_lvl_info = self.dummy_num.clone();
        self.d_hash_bloom = self.dummy_num.clone();
        self.d_global_hash = self.dummy_num.clone();
        self.d_matches = self.dummy_num.clone();
        self.d_dedupe_table = self.dummy_num.clone();
        self.d_dedupe_slots = self.dummy_num.clone();
        self.d_dedupe_out = self.dummy_num.clone();
        self.d_dedupe_chunk_dims = self.dummy_num.clone();
        self.d_dedupe_chunk_meta = self.dummy_num.clone();
        self.d_dedupe_chunk_vc = self.dummy_num.clone();
        self.d_dedupe_chunk_traces = self.dummy_num.clone();
        self.d_local_trace_bases = self.dummy_num.clone();
        let _ = self.client.memory_cleanup();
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
