# `src/`

Core crate entry point, expression representation, matching interface, and search configuration.

## Files

- **`main.rs`**: Validates `INPUTS` / `GOAL` / length bounds, runs CPU levels `1..=MAX_CACHE_LENGTH`, then dispatches `MAX_CACHE_LENGTH + 1 ..= MAX_LENGTH` to either CPU (`search/`) or GPU (`gpu/`) and optionally runs `find_expressions_inverse`.
- **`params.rs`**: Compile-time search configuration (`Num`, `INPUTS`, `GOAL`, `MAX_LENGTH`, `MAX_CACHE_LENGTH`, `MIN_MULTITHREAD_LENGTH`, `LITERALS`, `MAX_LITERAL`, operator lists, `ERROR_VALUE`, `ENABLE_INVERSE_SEARCH`, `Matcher`, and `GpuMatcher`).
- **`expr.rs`**:
  - `Expr`: AST node storing `left`/`right` `NonNull<Expr>` pointers into lower cache levels, `op_idx`, `var_count`, and evaluated `output: Vector`.
  - `NonNullExpr`: pointer wrapper hashed/compared by `output` for `HashSetCache`.
  - `ok_before_keyword` / `ok_after_keyword`: checks whether spacing can be omitted around keyword operators (`or`, `and`).
- **`matcher.rs`**: `Match` trait defining `EXACT_GOAL`, `MATCH_1BY1`, `MAX_BUCKET_SIZE`, `match_one`, `match_final`, `match_all`, `match_binary_1by1`, `match_unary_1by1`, and `output_has_conflict`.
- **`vec.rs`**: Fixed-size `Vector([Num; GOAL.len()])` wrapper and element-wise helpers.

## Submodules

- [`operator/`](operator/README.md) — operator definitions, precedence/associativity rules, and `out0` solvers
- [`search/`](search/README.md) — CPU search engine
- [`gpu/`](gpu/README.md) — CubeCL GPU search engine (`--features gpu`)
