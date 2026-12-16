# `src/gpu/`

CubeCL GPU search backend (compiled with one backend feature: `cuda`, `vulkan`, `hip`, or `metal`).

Handles uncached root lengths `MAX_CACHE_LENGTH + 1 ..= MAX_LENGTH` via GPU breadth/depth-first frontier streaming while keeping cached levels `1..=MAX_CACHE_LENGTH` on CPU and uploading a compact SoA representation to VRAM.

## Files

- **`mod.rs`**:
  - `check_gpu_supported`: validates `Num` width (`16`/`32`/`64`-bit), `INPUTS.len() <= 8`, `MAX_LENGTH <= 31`, and operator limits.
  - `GpuSearchContext`: sizes VRAM from `PYSEARCH_VRAM_BUDGET_MB` or `DEFAULT_VRAM_PCT` (with `HARD_VRAM_PCT` ceiling and `POOL_PACKING_PCT`), plans frontier capacities via `plan_frontier_caps`/`raise_cap` and retries allocation on failure, builds operator bitmasks per mode, runs `search_root_len` and `flush_frontier_level` (which first dedupes the frontier level on-device, see `launch.rs`/`kernels/dedupe.rs`), and reconstructs/prints matches on CPU via `reconstruct_and_print`.
- **`cache.rs`**:
  - `prepare_cache_level_meta` / `rebuild_cache_out_dims` / `upload_cache_level`: uploads SoA `all_cache_out_dims`, packed `meta`, `var_counts`, `out0` buckets (`bkt_*`, `scan_bkt_*`), and `out0_hash` per level.
  - `upload_global_hash`: uploads `d_global_hash` (64-bit hash slots: word0 = vector hash, word1 = prec + flat cache index for device-side full verify on hits) and `d_hash_bloom` (blocked 2-hash Bloom filter up to 1 MiB, `BLOOM_MAX_WORDS`).
  - Frontier space/count synchronization helpers.
- **`launch.rs`**: Batch-sizing and kernel dispatch (`launch_bin_leaf`, `launch_bin_preleaf_unary`, `emit_bin_nonleaf_batched`, `emit_unary_batched`, `emit_parens_batched`), including dynamic pre-counting (`k_bin_nonleaf_count`) when a frontier approaches capacity, plus lazy dedupe scratch allocation (`ensure_dedupe_scratch`) and chunked/sliced in-place dedupe (`dedupe_frontier_level`, disabled by `PYSEARCH_GPU_DEDUPE=0`).
- **`matcher.rs`**: Device-side `gpu_dim0_matches` and `gpu_match_vec` delegating to `GpuMatcher` from `src/params.rs`.
- **`ops.rs`**: Compile-time tuning constants (`BLOCK_SIZE`, `UNROLL_GOAL_DIMS`, `UNROLL_GOAL_ARRAYS`, `MAX_SCAN_BKT_LEN`, `BLOOM_*`, `DEDUPE_*`), metadata packing (including the single-variable var-count byte), 64-bit vector hashing (rotate-xor + fmix64, host/device identical), precedence checks, dedupe table sizing (`dedupe_table_len_for`), and overflow-safe integer helpers (`checked_mul_num`, `mod_inv_pow2`, `arith_shr`).

## Submodules

- [`kernels/`](kernels/README.md) — CubeCL `#[cube]` kernels and macro dispatchers
- [`operators/`](operators/README.md) — CubeCL `GpuBinaryOp` and `GpuUnaryOp` implementations
