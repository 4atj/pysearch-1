# `src/gpu/operators/`

CubeCL device-side implementations of `GpuBinaryOp` and `GpuUnaryOp` mirroring the CPU operators in `src/operator/`.

## Files

- **`mod.rs`**: Defines the `GpuBinaryOp` and `GpuUnaryOp` `#[cube]` traits (`gpu_can_apply`, `gpu_apply_raw`, `gpu_solve_out0`, `gpu_outer_dim_ok`, `gpu_tile_can_skip`, `gpu_tile_early_break`, `gpu_shift_matches`).
- **`arith.rs`**: `OpAdd`, `OpSub`, `OpMul`, `OpModFloor`, `OpModTrunc`, `OpDivFloor`, `OpDivTrunc`, `OpGcd`, and `OpExp` (including modular-inverse `OpMul` solver and tile bounds for floor div/mod).
- **`bitwise.rs`**: `OpBitOr`, `OpBitXor`, `OpBitAnd`, `OpBitShl`, `OpBitShlWrap`, `OpBitShr`, and `OpBitShrWrap` (including inline shift matching).
- **`cmp.rs`**: `OpLt`, `OpLe`, `OpGt`, `OpGe`, `OpEq`, and `OpNe` (with bucket-range tile skipping).
- **`logical.rs`**: Python-style `or` / `and` keyword-spacing variants (`OpOr`, `OpSpaceOr`, `OpOrSpace`, `OpSpaceOrSpace`, `OpAnd`, `OpSpaceAnd`, `OpAndSpace`, `OpSpaceAndSpace`), symbol aliases (`OpOrSymbol`, `OpAndSymbol`), and logical `OpOrLogical` / `OpAndLogical`.
- **`unary.rs`**: `OpBitNeg` (`~`), `OpNeg` (`-`), and `OpNot` (`not`).
