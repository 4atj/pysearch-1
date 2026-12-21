# pysearch

Brute-force search tool for short Python expressions (for code golf), with multi-threaded CPU search and CubeCL GPU acceleration.

## Usage

Edit the search parameters in `src/params.rs`, then run:

```sh
# Pure CPU
cargo run --release

# With GPU acceleration (pick one backend)
cargo run --release --features cuda
cargo run --release --features vulkan
cargo run --release --features hip
cargo run --release --features metal
```

In `src/main.rs` you can change the `#[path = "params.rs"]` attribute to manage multiple configurations (e.g. `params-fizzbuzz.rs`).

### Configuration (`src/params.rs`)

Invalid inputs and thresholds fail fast in `validate_input` (`src/main.rs`).

- **`INPUTS` / `GOAL`**: Define each input variable (`name`, `vec`, `min_uses`, `max_uses`) and the target `GOAL` output slice.
- **`MAX_LENGTH` / `MAX_CACHE_LENGTH`**:
  - Lengths `1..=MAX_CACHE_LENGTH` are cached in memory and deduplicated by output vector (keeping highest precedence).
  - Lengths `MAX_CACHE_LENGTH + 1 ..= MAX_LENGTH` are searched without caching full expression trees.
  - Defaults: `MAX_LENGTH = 14`, `MAX_CACHE_LENGTH = 7` (`MAX_LENGTH - 7`, recommended for GPU). Recommended for CPU: `MAX_LENGTH - 5`.
- **`FRONTIER_DEDUPE_MAX_LVL`**: Highest GPU frontier level deduplicated at flush entry (default `MAX_LENGTH - 4`). Raise to dedupe more levels or lower to save dedupe time.
- **`GLOBAL_HASH_DEDUPE_MAX_LVL`**: Highest length pruned against the cached-output hash in unbucketed CPU search and on GPU (default `MAX_LENGTH - 2` for CPU builds, `MAX_LENGTH - 3` when GPU support is compiled). Raise to prune more or lower if hash lookups cost more than they save.
- **`BUCKETED_HASH_DEDUPE_MAX_LVL`**: Highest length pruned against the cached-output hash in bucketed CPU search (default `MAX_LENGTH - 3`; lower if bucket hash lookups cost more than they prune).
- **`MIN_FUSED_LVL`**: Lowest GPU level handled by the fused tail (default `MAX_LENGTH - 1` skips fusion; use `MAX_LENGTH - 2` to fuse the final frame or `MAX_LENGTH - 3` to fuse both final frames, requiring lower `FRONTIER_DEDUPE_MAX_LVL`).
- **`MIN_MULTITHREAD_LENGTH`**: Length at which CPU search switches to Rayon parallelism (default `MAX_CACHE_LENGTH + 1`; lower to parallelize earlier, raise if overhead dominates, or set above `MAX_LENGTH` to stay single-threaded).
- **`LITERALS` / `MAX_LITERAL`**: Explicit literals plus all integers `1..=MAX_LITERAL`; larger ranges provide bigger constants at the cost of more literal candidates.
- **`MatcherConfig`**: Namespace for shared CPU/GPU matcher settings: `EXACT_GOAL` (exact-goal matching; `false` disables exact-goal pruning/hashing), `MATCH_1BY1` (element-by-element leaf checks; `false` calls `match_all` directly), `MAX_BUCKET_SIZE` (`output[0]` bucket size; `None` disables bucketing), and `MAX_CONFLICT_LENGTH` (highest length using `output_has_conflict` pruning; default `MAX_LENGTH - 4` with GPU support, `MAX_LENGTH - 2` on CPU; raise to prune more or lower if conflict checks cost more).
- **`Matcher` / `GpuMatcher`**: Custom output matching API. CPU `Match::new()` uses global `GOAL` / `INPUTS` directly. GPU `GpuMatcher::new()` receives `goal` and the 2D CubeCL `Tensor<Num>` inputs (shape `[INPUTS.len(), GOAL.len()]`, row-major) on each `match_one`, `match_all`, and `match_final` call; `output_has_conflict` receives `goal`. `GpuMatcher::match_all` is an associated function that creates a fresh matcher and runs `match_final` internally. Override these methods as needed.
- **`ERROR_VALUE` / `ENABLE_INVERSE_SEARCH`**: Optional sentinel value for domain/division errors and invertible-operator search up to `2 * MAX_CACHE_LENGTH + 1`.

### GPU Tuning

Optional GPU environment variable:
- `PYSEARCH_VRAM_BUDGET_MB`: Total VRAM budget in MiB for GPU buffers (cache, hash tables, traces, and frontier buffers), capped at the device's reported memory. Defaults to 90% of device memory.

```sh
PYSEARCH_VRAM_BUDGET_MB=4096 cargo run --release --features cuda
```

See `src/gpu/README.md` for kernel and buffer tuning constants.

## Example

Let's golf this Python code!

```py
# 139 bytes
x = y = 0
for c in input():
    if c == 'E': x += 1
    if c == 'W': x -= 1
    if c == 'N': y += 1
    if c == 'S': y -= 1
    print(x, y)
```

It reads a string of compass direction letters and prints coordinates walking across a grid. Let's say the rules guarantee that this string will only consist of `EWNS` and no other letters.

Applying some standard golf tricks, we get:

```py
# 75 bytes
x=y=0
for c in input():x+=(c=='E')-(c=='W');y+=(c=='N')-(c=='S');print(x,y)
```

Let's introduce numbers we can do math on. This makes the code longer for now, but it'll pay off:

```py
# 80 bytes...
x=y=0
for n in map(ord,input()):x+=(n==69)-(n==87);y+=(n==78)-(n==83);print(x,y)
```

It'd be nice to golf down `x+=(n==69)-(n==87)`. We just need _any_ expression that maps the possible inputs `(69, 87, 78, 83)` to `(1, -1, 0, 0)`. We ask pysearch:

```rs
pub const INPUTS: &[Input] = &[Input {
    name: "n",
    vec: &[69, 87, 78, 83],
    min_uses: 1,
    max_uses: 255,
}];

pub const GOAL: &[Num] = &[1, -1, 0, 0];
```

And it finds `n%5-3`:

```txt
$ cargo run --release
Finding length 1...
...
n%5-3
```

So we can just write `x+=n%5-3`.

We do the same for `y`, with `GOAL = &[0, 0, 1, -1]`, and it finds `1-n//2%3`. Now our code is a lot shorter:

```py
# 63 bytes 🎉
x=y=0
for n in map(ord,input()):x+=n%5-3;y+=1-n//2%3;print(x,y)
```

## Documentation

- [`src/`](src/README.md) — entry point, AST, matcher, vector type, and parameters
- [`src/operator/`](src/operator/README.md) — Python operator traits, precedence, keyword rules, and algebraic solvers
- [`src/search/`](src/search/README.md) — CPU cached & DFS search (single-expr and `out0`-bucketed)
- [`src/gpu/`](src/gpu/README.md) — CubeCL GPU host orchestration, VRAM cache, and launch logic
- [`src/gpu/kernels/`](src/gpu/kernels/README.md) — CubeCL GPU kernels and comptime operator dispatchers
