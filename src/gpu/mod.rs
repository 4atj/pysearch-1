mod cache;
mod kernels;
mod launch;
mod matcher;
mod operators;
mod ops;

use std::sync::atomic::Ordering;

use cubecl::prelude::*;
use cubecl::server::Handle;

use crate::{
    expr::Expr,
    matcher::{inputs_buffer, Match as _},
    operator::{
        UnaryOp, MAX_BINARY_OP_LEN, MIN_BINARY_OP_LEN, OP_BINARY_INDEX_TABLE, OP_INDEX_PARENS,
        OP_UNARY_INDEX_TABLE,
    },
    params::{
        Matcher, MatcherConfig, Num, BINARY_OPERATORS, BINARY_OP_META, ERROR_VALUE, GOAL, INPUTS,
        MAX_CACHE_LENGTH, MAX_LENGTH, MIN_FUSED_LVL, UNARY_OPERATORS, UNARY_OP_META,
    },
    progress::Progress,
    progress::ProgressReporter,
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
    // True iff h_count == h_upper == device-side count, i.e. no emit
    // batch has been enqueued since the last sync/reset/alloc. Emit
    // increments are worst-case (direct) or can_apply counts (count
    // path, which overcounts actual emits), so any emit clears it.
    // While exact, sync_frontier_count readbacks are redundant.
    exact: bool,
}

struct ProgressSyncState {
    // Real work units shown in the report, credited only once a readback
    // confirms that the launches producing them have completed.
    pending_work: u64,
    // Cost units estimate how long the pending launches take on the GPU.
    // Each kernel weights its work by its measured relative cost so that
    // checkpoints land near the reporter interval for every kernel family.
    pending_cost: u64,
    // When the last stream marker was submitted. A launch that stays below
    // the cost threshold still flushes after one reporter interval so sparse
    // host-bound stages do not go stale.
    last_checkpoint: std::time::Instant,
}

struct ProgressSyncShared {
    state: std::sync::Mutex<ProgressSyncState>,
    // Sender side of the marker queue. The launch thread submits markers
    // directly at checkpoint boundaries so a fence always lands after exactly
    // the launches it accounts for; the waiter only awaits completed fences.
    marker_tx: std::sync::Mutex<Option<std::sync::mpsc::Sender<(ProgressMarker, u64)>>>,
    // Estimated total GPU-time cost for the current stage. It starts from a
    // conservative plan and is only lowered as real flush costs are observed,
    // so the displayed fraction never stalls waiting for a rising estimate.
    estimated_total: std::sync::atomic::AtomicU64,
    // Refined denominator target from observed flush costs. It is lower-only;
    // the published denominator follows it with a short time constant so a
    // recalibration does not make the percentage jump in one update.
    target_total: std::sync::atomic::AtomicU64,
    // Last time the published denominator was refined. Used to make the
    // downward smoothing rate depend on elapsed time, not update count.
    last_estimate_refine: std::sync::Mutex<std::time::Instant>,
    // Cost already confirmed complete by readbacks or stream markers.
    done_cost: std::sync::atomic::AtomicU64,
    // Cumulative model cost of work launched inside flush_frontier_level.
    flush_cost_launched: std::sync::atomic::AtomicU64,
    // Cumulative root nonleaf emit work launched; paired with
    // flush_cost_launched to calibrate the flush-cost estimate.
    root_emit_work: std::sync::atomic::AtomicU64,
}

type ProgressMarker = std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>>;

struct ProgressSyncGuard {
    shared: std::sync::Arc<ProgressSyncShared>,
    waiter: Option<std::thread::JoinHandle<()>>,
}

impl Drop for ProgressSyncGuard {
    fn drop(&mut self) {
        // Closing the marker queue lets the waiter finish after the markers
        // already submitted. Stage teardown has synchronized the stream, so
        // this join does not wait on unfinished GPU work.
        self.shared
            .marker_tx
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
        if let Some(handle) = self.waiter.take() {
            let _ = handle.join();
        }
    }
}

fn wait_progress_marker(mut marker: ProgressMarker) {
    use std::task::{Context, Poll, Wake, Waker};
    struct NoopWake;
    impl Wake for NoopWake {
        fn wake(self: std::sync::Arc<Self>) {}
    }
    let waker = Waker::from(std::sync::Arc::new(NoopWake));
    let mut cx = Context::from_waker(&waker);
    loop {
        match std::future::Future::poll(marker.as_mut(), &mut cx) {
            Poll::Ready(()) => return,
            Poll::Pending => std::thread::sleep(std::time::Duration::from_millis(1)),
        }
    }
}

// Time constant for the denominator to approach a refined target. The
// refinement target can move down noticeably when late flush ratios arrive;
// trailing it over a few reporter intervals keeps percentage updates tied to
// completed work instead of jumping when the estimate changes.
const ESTIMATE_REFINE_TAU_SECS: f64 = 0.35;

// Publish the completed-cost fraction using the current denominator. The
// target only shrinks and the smoothed denominator only approaches it from
// above, so this is monotonic as long as done_cost grows.
fn publish_gpu_progress(shared: &ProgressSyncShared) {
    let mut total = shared.estimated_total.load(Ordering::Relaxed);
    let target = shared.target_total.load(Ordering::Relaxed);
    let now = std::time::Instant::now();
    let dt = {
        let mut last = shared
            .last_estimate_refine
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dt = now.saturating_duration_since(*last).as_secs_f64();
        *last = now;
        dt
    };
    if target > 0 && target < total && dt > 0.0 {
        let alpha = 1.0 - (-dt / ESTIMATE_REFINE_TAU_SECS).exp();
        let refined = total as f64 - alpha * (total - target) as f64;
        let next = (refined.round() as u64).clamp(target, total);
        if next < total {
            shared.estimated_total.store(next, Ordering::Relaxed);
            total = next;
        }
    }
    if total == 0 {
        return;
    }
    let done = shared.done_cost.load(Ordering::Relaxed);
    Progress.set(done as f64 / total as f64);
}

// Aim checkpoints slightly below the reporter's update interval so each
// displayed count reflects freshly completed GPU work. The cost weights are
// calibrated to this threshold rather than adapting at runtime, so JIT
// compile spikes or incidental readbacks cannot inflate chunk sizes.
const DEFAULT_PROGRESS_THRESHOLD: u64 = 6_400_000_000;
// Short stages have totals far below the default threshold. Dividing the
// stage total into this many checkpoints keeps their percentage moving too;
// the default threshold caps the cadence on long stages where a small
// fraction of the total already represents a full reporter interval.
const PROGRESS_CHECKPOINTS: u64 = 24;
// Credit completed work promptly even when pending launches stay below the
// cost threshold (e.g. host-bound launch loops or mandatory readbacks that
// reset the pending snapshot before it reaches the threshold).
const PROGRESS_SYNC_INTERVAL: std::time::Duration = std::time::Duration::from_millis(60);

fn progress_threshold(estimated_total: u64) -> u64 {
    if estimated_total == 0 {
        return DEFAULT_PROGRESS_THRESHOLD;
    }
    (estimated_total / PROGRESS_CHECKPOINTS).clamp(1, DEFAULT_PROGRESS_THRESHOLD)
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
    // Dedupe scratch: mark table, per-item key slots, chunk buffers, and counter.
    // `dedupe_enabled` is cleared if scratch allocation fails.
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

    progress: Option<Progress>,
    progress_sync: std::sync::Arc<ProgressSyncShared>,
    // Depth of nested flush_frontier_level calls; zero at top-level flushes.
    flush_depth: usize,
    progress_root_plan_cost: u64,
    progress_root_emit_total: u64,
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
        // Keep the largest per-level buffer (out_dims) inside the 32-bit address range.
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
            // Leave headroom below the single-allocation page limit (CUDA probe/bind).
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

        let goal_is_binary = !MatcherConfig::EXACT_GOAL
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
                                && MatcherConfig::EXACT_GOAL
                                && is_leaf
                                && meta.supports_hash_probe
                                && (goal_is_binary || !meta.is_binary_only)
                        }
                        MODE_BSCAN_PRELEAF | MODE_BSCAN_MAX => {
                            is_leaf
                                && (goal_is_binary || !meta.is_binary_only)
                                && (!GPU_BUCKETING
                                    || !MatcherConfig::EXACT_GOAL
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

        let d_goal = client.create_from_slice(Num::as_bytes(GOAL));
        let d_inputs = client.create_from_slice(Num::as_bytes(inputs_buffer()));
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
            dedupe_enabled: true,
            d_dedupe_table: dummy_num.clone(),
            dedupe_table_len: 0,
            d_dedupe_slots: dummy_num.clone(),
            dedupe_slots_len: 0,
            d_dedupe_out: client.create_from_slice(u32::as_bytes(&[0u32])),
            d_dedupe_chunk_dims: dummy_num.clone(),
            d_dedupe_chunk_meta: dummy_num.clone(),
            d_dedupe_chunk_vc: dummy_num.clone(),
            d_dedupe_chunk_traces: dummy_num.clone(),
            progress: None,
            progress_sync: std::sync::Arc::new(ProgressSyncShared {
                state: std::sync::Mutex::new(ProgressSyncState {
                    pending_work: 0,
                    pending_cost: 0,
                    last_checkpoint: std::time::Instant::now(),
                }),
                marker_tx: std::sync::Mutex::new(None),
                estimated_total: std::sync::atomic::AtomicU64::new(0),
                target_total: std::sync::atomic::AtomicU64::new(0),
                last_estimate_refine: std::sync::Mutex::new(std::time::Instant::now()),
                done_cost: std::sync::atomic::AtomicU64::new(0),
                flush_cost_launched: std::sync::atomic::AtomicU64::new(0),
                root_emit_work: std::sync::atomic::AtomicU64::new(0),
            }),
            flush_depth: 0,
            progress_root_plan_cost: 0,
            progress_root_emit_total: 0,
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
        // Keep resident frontier slots through end_lvl - 1 for fused root unary/parens.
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
                        // Probe failure means aggregate pressure: shrink budget, not buf_limit.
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
        self.credit_progress_after_sync();
        Ok(u32::from_bytes(&bytes)[0])
    }

    fn reset_progress_checkpoint(&self) {
        let mut state = self
            .progress_sync
            .state
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        state.pending_work = 0;
        state.pending_cost = 0;
        state.last_checkpoint = std::time::Instant::now();
        self.progress_sync
            .estimated_total
            .store(0, Ordering::Relaxed);
        self.progress_sync.target_total.store(0, Ordering::Relaxed);
        *self
            .progress_sync
            .last_estimate_refine
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = std::time::Instant::now();
        self.progress_sync.done_cost.store(0, Ordering::Relaxed);
        self.progress_sync
            .flush_cost_launched
            .store(0, Ordering::Relaxed);
        self.progress_sync
            .root_emit_work
            .store(0, Ordering::Relaxed);
    }

    /// Start the background marker waiter. The launch thread submits markers
    /// directly from `note_progress` at checkpoint boundaries, so a fence
    /// always follows exactly the launches it accounts for. The waiter only
    /// blocks until each fence completes, then credits that snapshot.
    fn start_progress_sync(&self) -> ProgressSyncGuard {
        let shared = self.progress_sync.clone();
        let waiter_shared = shared.clone();
        let (tx, rx) = std::sync::mpsc::channel::<(ProgressMarker, u64)>();
        *shared.marker_tx.lock().unwrap_or_else(|e| e.into_inner()) = Some(tx);
        let waiter = std::thread::Builder::new()
            .name("gpu-progress-wait".to_string())
            .spawn(move || {
                for (marker, cost) in rx {
                    wait_progress_marker(marker);
                    if cost > 0 {
                        waiter_shared.done_cost.fetch_add(cost, Ordering::Relaxed);
                        publish_gpu_progress(&waiter_shared);
                    }
                }
            })
            .expect("failed to spawn GPU progress waiter");
        ProgressSyncGuard {
            shared,
            waiter: Some(waiter),
        }
    }

    /// Submit a stream fence for the work accumulated since the last
    /// checkpoint. Called on the launch thread so the fence is recorded before
    /// any later launch can be enqueued; the waiter only awaits completion.
    fn submit_progress_marker(&self, cost: u64) {
        let tx = self
            .progress_sync
            .marker_tx
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let Some(tx) = tx else {
            return;
        };
        let future = self.client.sync();
        let marker: ProgressMarker = Box::pin(async move {
            let _ = future.await;
        });
        let _ = tx.send((marker, cost));
    }

    /// Item count for a GPU launch whose cost reaches one checkpoint
    /// threshold so a marker is submitted for each chunk. Uses the exact
    /// (unrounded) cost formula to account for the single rounding step
    /// `note_progress` applies to the whole chunk. Returns all items when
    /// progress tracking is inactive.
    fn progress_chunk_items(&self, units_per_item: u64, weight: u64, total_items: usize) -> usize {
        if self.progress.is_none() || units_per_item == 0 || total_items == 0 {
            return total_items;
        }
        // Match the chunk budget to the checkpoint threshold: a chunk should
        // complete within roughly one reporter interval, and large kernels
        // still retain the minimum chunk sizes set by their launch paths.
        let target = self.progress_sync.target_total.load(Ordering::Relaxed);
        let budget = progress_threshold(target).max(1);
        let denominator = (units_per_item as u128).saturating_mul(weight.max(1) as u128);
        if denominator == 0 {
            return total_items;
        }
        // Smallest item count whose rounded cost reaches the threshold:
        // ceil(items * units * weight / 100) >= budget.
        let numerator = 100u128.saturating_mul((budget - 1) as u128);
        let items = (numerator / denominator + 1).min(total_items as u128);
        items as usize
    }

    fn credit_progress_after_sync(&self) {
        if self.progress.is_none() {
            return;
        }
        {
            let mut state = self
                .progress_sync
                .state
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if state.pending_work == 0 {
                return;
            }
            let done_cost = state.pending_cost;
            state.pending_work = 0;
            state.pending_cost = 0;
            self.progress_sync
                .done_cost
                .fetch_add(done_cost, Ordering::Relaxed);
        };
        publish_gpu_progress(&self.progress_sync);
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
    fn inputs_tensor(&self) -> TensorArg {
        // Row-major [NUM_INPUTS, GOAL_LEN] buffer from `matcher::inputs_buffer()`.
        unsafe {
            TensorArg::from_raw_parts(
                self.d_inputs.clone(),
                [GOAL_LEN, 1].into(),
                [NUM_INPUTS, GOAL_LEN].into(),
            )
        }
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

    pub(super) fn note_root_emit_work(&self, work: u64) {
        self.progress_sync
            .root_emit_work
            .fetch_add(work, Ordering::Relaxed);
    }

    /// Record progress for GPU launches just enqueued. `units` is real work
    /// shown to the user; `weight` scales it to an estimated GPU-time cost so
    /// checkpoints land near the reporter interval for every kernel family.
    pub(super) fn note_progress(&self, units: u64, weight: u64) {
        if self.progress.is_none() || units == 0 {
            return;
        }
        let cost = units.saturating_mul(weight.max(1)).div_ceil(100).max(1);
        if self.flush_depth > 0 {
            self.progress_sync
                .flush_cost_launched
                .fetch_add(cost, Ordering::Relaxed);
        }
        let now = std::time::Instant::now();
        let checkpoint = {
            let mut state = self
                .progress_sync
                .state
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            state.pending_work = state.pending_work.saturating_add(units);
            state.pending_cost = state.pending_cost.saturating_add(cost);
            let threshold =
                progress_threshold(self.progress_sync.estimated_total.load(Ordering::Relaxed));
            let stale =
                now.saturating_duration_since(state.last_checkpoint) >= PROGRESS_SYNC_INTERVAL;
            if state.pending_work > 0 && (state.pending_cost >= threshold || stale) {
                let cost = state.pending_cost;
                state.pending_work = 0;
                state.pending_cost = 0;
                state.last_checkpoint = now;
                Some(cost)
            } else {
                None
            }
        };
        if let Some(cost) = checkpoint {
            self.submit_progress_marker(cost);
        }
    }

    /// Re-estimate the stage total from observed flush cost per root-emit work.
    /// Called only at top-level flush boundaries, after the cumulative flush
    /// cost and root-emit work launched so far are known. The estimate is only
    /// lowered: a conservative initial denominator may shrink as real flush
    /// ratios arrive, but never grows, so the percentage cannot stall.
    fn recalibrate_flush_estimate(&self) {
        let root_total = self.progress_root_emit_total;
        let root_done = self.progress_sync.root_emit_work.load(Ordering::Relaxed);
        let flush_done = self
            .progress_sync
            .flush_cost_launched
            .load(Ordering::Relaxed);
        if root_total == 0 || root_done == 0 || flush_done == 0 {
            return;
        }
        // Early root emissions are filtered heavily, so their observed flush
        // ratio badly underestimates the deeper cascades they will trigger.
        // Wait until at least half the root work has launched before using
        // the ratio to lower the denominator.
        if root_done.saturating_mul(2) < root_total {
            return;
        }
        let remaining_root = root_total.saturating_sub(root_done);
        // Multiply in u128: flush_done * remaining_root easily exceeds u64
        // for long stages, and saturating that product would collapse the
        // remaining estimate and send the percentage to 100% early.
        let extra_flush =
            ((flush_done as u128 * remaining_root as u128) / root_done as u128) as u64;
        let total_flush_est = flush_done.saturating_add(extra_flush);
        let new_total = self
            .progress_root_plan_cost
            .saturating_add(total_flush_est)
            .max(1);
        let prev = self.progress_sync.target_total.load(Ordering::Relaxed);
        if prev == 0 || new_total < prev {
            self.progress_sync
                .target_total
                .store(new_total, Ordering::Relaxed);
            publish_gpu_progress(&self.progress_sync);
        }
    }

    pub(super) fn flush_frontier_level(&mut self, cur_len: usize) -> Result<(), String> {
        let before = self
            .progress_sync
            .flush_cost_launched
            .load(Ordering::Relaxed);
        self.flush_depth += 1;
        let res = self.flush_frontier_level_inner(cur_len);
        self.flush_depth -= 1;
        if res.is_ok() && self.flush_depth == 0 {
            let after = self
                .progress_sync
                .flush_cost_launched
                .load(Ordering::Relaxed);
            if after > before {
                self.recalibrate_flush_estimate();
            }
        }
        res
    }

    fn flush_frontier_level_inner(&mut self, cur_len: usize) -> Result<(), String> {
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

        let first_next_len = cur_len + 1 + MIN_BINARY_OP_LEN;
        for next_len in first_next_len..=MAX_LENGTH {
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

    pub fn search_root_len(
        &mut self,
        cache: &Cache,
        n: usize,
        stage_label: &str,
    ) -> Result<(), String> {
        let mut stage_progress = ProgressReporter::start(stage_label);
        let (root_plan_cost, root_emit_total) = self.root_cost_plan(n);
        let flush_item_cost = self.flush_cost_per_item(n);
        // Conservative initial flush prior. Root emits are filtered before
        // they become frontier items, so the planner's per-item cost
        // overestimates actual flush cost by roughly 7x. A 0.16 factor sits
        // just above the largest measured ratio (0.148) and leaves room for
        // run-to-run variance; top-level flush boundaries then lower the
        // denominator as real flush costs arrive.
        let flush_prior = if root_emit_total > 0 && flush_item_cost > 0 {
            root_emit_total
                .saturating_mul(flush_item_cost)
                .saturating_mul(4)
                / 25
        } else {
            0
        };
        let initial_total = root_plan_cost.saturating_add(flush_prior).max(1);
        self.reset_progress_checkpoint();
        self.progress_root_plan_cost = root_plan_cost;
        self.progress_root_emit_total = root_emit_total;
        self.progress_sync
            .estimated_total
            .store(initial_total, Ordering::Relaxed);
        self.progress_sync
            .target_total
            .store(initial_total, Ordering::Relaxed);
        crate::progress::begin_work(initial_total);
        self.progress = Some(stage_progress.handle());
        let progress_sync = self.start_progress_sync();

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
                let leaf = self.has_any_ops(op_len, n, true);
                let nonleaf = n < MAX_LENGTH && self.has_any_ops(op_len, n, false);

                if leaf {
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
                if nonleaf {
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
        drop(progress_sync);
        crate::progress::complete_work();
        self.progress = None;
        stage_progress.finish();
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
