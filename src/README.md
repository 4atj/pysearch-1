# `src/`

Core crate entry point, expression representation, matching interface, and search configuration.

## Files

- **`main.rs`**: Validates inputs, lengths, thresholds, and matcher settings, runs CPU levels `1..=MAX_CACHE_LENGTH`, then dispatches `MAX_CACHE_LENGTH + 1 ..= MAX_LENGTH` to either CPU (`search/`) or GPU (`gpu/`) with a per-stage progress reporter for CPU and GPU stages, and optionally runs `find_expressions_inverse`.
- **`params.rs`**: Compile-time search configuration (`Num`, `INPUTS`, `GOAL`, `MAX_LENGTH`, `MAX_CACHE_LENGTH`, `FRONTIER_DEDUPE_MAX_LVL`, `GLOBAL_HASH_DEDUPE_MAX_LVL`, `BUCKETED_HASH_DEDUPE_MAX_LVL`, `MIN_FUSED_LVL`, `MIN_MULTITHREAD_LENGTH`, `MatcherConfig` (`EXACT_GOAL`, `MATCH_1BY1`, `MAX_BUCKET_SIZE`, `MAX_CONFLICT_LENGTH`), `LITERALS`, `MAX_LITERAL`, operator lists, `ERROR_VALUE`, `ENABLE_INVERSE_SEARCH`, `Matcher`, and `GpuMatcher`). CPU `Matcher` uses global `GOAL` / `INPUTS`; GPU `GpuMatcher` receives `goal` plus a 2D CubeCL `Tensor<Num>` (`shape = [INPUTS.len(), GOAL.len()]`) per call, and its associated `match_all` creates a fresh matcher and calls `match_final` internally.
- **`progress.rs`**: Stage-local progress fraction shared by CPU and GPU stages plus a background reporter thread that refreshes `Progress (Finding length ...): N% | elapsed ... | ETA ...` in place on stderr terminals (or prints periodic lines when redirected) and clears the line when the stage finishes.
- **`expr.rs`**:
  - `Expr`: AST node storing `left`/`right` `NonNull<Expr>` pointers into lower cache levels, `op_idx`, `var_count`, and evaluated `output: Vector`.
  - `NonNullExpr`: pointer wrapper hashed/compared by `output` for `HashSetCache`.
  - `ok_before_keyword` / `ok_after_keyword`: checks whether spacing can be omitted around keyword operators (`or`, `and`).
- **`matcher.rs`**: `inputs_buffer` (row-major backing buffer for the GPU 2D tensor upload) and the `Match` trait defining `new()`, `match_one`, `match_final`, `match_all`, `match_binary_1by1`, `match_unary_1by1`, and `output_has_conflict`. CPU matchers use global `GOAL` / `INPUTS`.
- **`vec.rs`**: Fixed-size `Vector([Num; GOAL.len()])` wrapper and element-wise helpers.

## Submodules

- [`operator/`](operator/README.md) — operator definitions, precedence/associativity rules, and `out0` solvers
- [`search/`](search/README.md) — CPU search engine
- [`gpu/`](gpu/README.md) — CubeCL GPU search engine
