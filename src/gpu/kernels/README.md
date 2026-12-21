# `src/gpu/kernels/`

CubeCL GPU kernels and comptime operator dispatchers used by `src/gpu/launch.rs`. Kernels receive `inputs` as a 2D `Tensor<Num>` (`shape = [NUM_INPUTS, GOAL_LEN]`) rather than a flattened slice.

## Files

- **`mod.rs`**: Re-exports `binary`, `dedupe`, `fused`, and `unary` kernel modules.
- **`dedupe.rs`**: Within-frontier dedupe at flush entry — `k_dedupe_mark` (exact semantic-key hash table with operator/precedence bits masked out and highest-precedence tie-breaking), `k_dedupe_chunk_copy` / `k_dedupe_chunk_store` (chunked in-place compaction through fixed scratch), and `k_fill_u32` (also used to fill the mark table and reset counters).
- **`binary.rs`**:
  - `k_bin_leaf_fast`: exact-goal `out0` hash-probe leaf kernel (with optional fused trailing unary check and early rejection on failing dimensions).
  - `k_bin_leaf_bucket_scan`: shared-memory bucket-tile scan kernel for non-unique / fallback leaf operators.
  - `k_bin_leaf_flat`: unbucketed direct-scan fallback leaf kernel used when `GPU_BUCKETING` is false.
  - `k_bin_preleaf_unary`: pairs `left x right` at `MAX_LENGTH - 1` and checks both direct matches and trailing unary matches at `MAX_LENGTH`.
  - `k_bin_nonleaf_count`: block-reduced candidate counter used to size batches safely before frontier emission.
  - `k_bin_nonleaf_emit`: evaluates valid binary combinations across all `GOAL_LEN` dimensions, records matches, and emits non-pruned expressions to the next frontier.
- **`fused.rs`**: Fused-tail kernels (`k_fused_bin_nonroot`, `k_fused_bin_root`, `k_fused_unary`, `k_fused_parens`) that emit last-level frames and immediately expand leaf completions to `MAX_LENGTH`, using a per-level local trace cache and shared trace/match recording helpers.
- **`bin_ops.rs`**: Kernel inner helpers (`leaf_fast_dir`, `bucket_scan_eval_op`, `preleaf_unary_op_dir`, `eval_nonleaf_op_vec`).
- **`dispatch.rs`**: Macro-generated comptime dispatchers (`gpu_bin_can_apply`, `op_apply_raw`, `op_solve_out0`, `op_outer_dim_ok`, `op_tile_can_skip`, `op_tile_early_break`, `op_shift_matches`, `uop_apply_raw`) plus `gpu_bin_apply_` / `gpu_unary_apply_` `ERROR_VALUE` wrappers.
- **`helpers.rs`**: SoA array loaders, `lookup_out0_bucket`, `is_pruned_by_global_hash` (Bloom + `d_global_hash`), `emit_to_frontier` (including conflict pruning gated by `MatcherConfig::MAX_CONFLICT_LENGTH`), `record_root_match`, `record_frontier_match` (fixed 16-bit parent-length encoding), `check_bin_tail_match`, and `check_leaf_bucket`.
- **`unary.rs`**:
  - `k_zero_u32`: resets device atomic counters.
  - `k_probe_buf`: device memory init probe.
  - `k_unary_leaf` / `k_parens_unary_leaf`: 1-step and 2-step leaf match checks.
  - `k_unary_emit` / `k_parens_emit`: non-leaf unary and parenthesized frontier emission.
