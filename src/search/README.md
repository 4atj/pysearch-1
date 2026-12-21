# `src/search/`

CPU expression search engine supporting both cached enumeration (`1..=MAX_CACHE_LENGTH`) and uncached DFS (`MAX_CACHE_LENGTH + 1 ..= MAX_LENGTH`).

## Files

- **`mod.rs`**: Module declarations and public re-exports.
- **`types.rs`**:
  - `CacheLevel` (`exprs` + `out0_buckets` runs), `Cache`, and `HashSetCache`.
  - Helper functions `iter_buckets`, `can_use_required_vars`, `is_leaf_expr`, `add_var_counts`, `positive_integer_length`, and `HAS_UNLIMITED_VAR`.
- **`driver.rs`**:
  - `find_variables_and_literals`: generates variable and literal expressions of length `n`.
  - `add_to_cache`: deduplicates `cn` against `hashset_cache` by `output` (keeping highest precedence) and builds `out0_buckets` when `MatcherConfig::MAX_BUCKET_SIZE.is_some()`.
  - `find_expressions` / `find_expressions_multithread`: single-threaded and Rayon parallel drivers; both credit stage work to `progress` (cache levels scanned plus the parens/unary passes).
  - `find_expressions_inverse`: meets-in-the-middle search up to `2 * MAX_CACHE_LENGTH + 1` using invertible binary operators.
- **`single.rs`**: Unbucketed search (`MatcherConfig::MAX_BUCKET_SIZE = None`), pruning via `hashset_cache` (gated by `GLOBAL_HASH_DEDUPE_MAX_LVL`) and `output_has_conflict` (gated by `MatcherConfig::MAX_CONFLICT_LENGTH`), with recursive DFS above `MAX_CACHE_LENGTH`.
- **`bucketed.rs`**: `output[0]`-bucketed search (`MatcherConfig::MAX_BUCKET_SIZE = Some(_)`), building per-level `CacheLevelIndex` hash/range tables (`CpuOut0Slot`) for `O(1)` exact-goal leaf probing and tile pruning; output-conflict pruning is gated by `MatcherConfig::MAX_CONFLICT_LENGTH` and hash deduplication by `BUCKETED_HASH_DEDUPE_MAX_LVL`.
