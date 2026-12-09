# `src/operator/`

Defines Python unary and binary operators, their syntax/precedence rules, CPU evaluation, and algebraic `output[0]` solvers.

## Responsibilities

- **Operator specifications (`BinaryOpSpec`, `UnaryOpSpec`)**:
  - Precedence (`PREC`), associativity (`RIGHT_ASSOC`), commutativity (`commutative`), short-circuiting (`short_circuit`), and boolean-output flags (`IS_BINARY_ONLY`).
  - Syntactic validity rules (`can_apply_bin`, `can_apply_unary`) including precedence/associativity pruning, canonical ordering for commutative ops, and keyword spacing (`ok_before_keyword`, `ok_after_keyword`).
  - Safe integer evaluation (`apply_bin_`, `vec_apply_bin`, `apply_unary_`, `vec_apply_unary`) respecting `ERROR_VALUE` and preventing overflow/divide-by-zero panics.
- **Exact-goal `out0` solvers (`CpuOut0Solve`)**:
  - Algebraic inversion for `output[0]` (`Targets`, `ShiftInline`, `BucketScan`, `None`) and cross-dimension outer pruning (`outer_dim_ok`, `bucket_slice_range`) used by bucketed CPU leaf matching.
- **Invertible-operator helpers**:
  - `HAS_INVERSE` and `vec_apply_inverse_bin` used by `find_expressions_inverse`.
- **Macro tables & hashing**:
  - `define_binary_operators!`, `define_unary_operators!`, `for_each_binary_op!`, `for_each_unary_op!`, `OP_BINARY_INDEX_TABLE`, `OP_UNARY_INDEX_TABLE`, `OP_INDEX_PARENS`, `BINARY_OP_META`, `UNARY_OP_META`, and `hash_u64`.
