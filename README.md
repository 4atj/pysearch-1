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

- **`INPUTS` / `GOAL`**: Define each input variable (`name`, `vec`, `min_uses`, `max_uses`) and the target `GOAL` output slice.
- **`MAX_LENGTH` / `MAX_CACHE_LENGTH`**:
  - Lengths `1..=MAX_CACHE_LENGTH` are cached in memory and deduplicated by output vector (keeping highest precedence).
  - Lengths `MAX_CACHE_LENGTH + 1 ..= MAX_LENGTH` are searched without caching full expression trees.
  - Recommended: `MAX_CACHE_LENGTH = MAX_LENGTH - 5` for CPU, `MAX_LENGTH - 7` for GPU (clamped to `>= 1`).
- **`MIN_MULTITHREAD_LENGTH`**: Length at which CPU search switches to Rayon parallelism.
- **`LITERALS` / `MAX_LITERAL`**: Explicit literals plus all integers `1..=MAX_LITERAL`.
- **`Matcher` / `GpuMatcher`**: Custom output matching (`EXACT_GOAL`, `MATCH_1BY1`, `MAX_BUCKET_SIZE`, `match_one`, `match_final`).
- **`ERROR_VALUE` / `ENABLE_INVERSE_SEARCH`**: Optional sentinel value for domain/division errors and invertible-operator search up to `2 * MAX_CACHE_LENGTH + 1`.

### GPU Tuning

Optional GPU memory environment variables:
- `PYSEARCH_VRAM_BUDGET_MB`: Total VRAM budget in MiB for GPU buffers (cache, hash tables, traces, and DFS frontier buffers), capped at the device's reported memory. Defaults to 90% of device memory (required only if the device does not report `max_memory`).
- `PYSEARCH_MAX_BUFFER_MB`: Maximum size in MiB for any single GPU buffer (e.g., frontier `out_dims` or shared trace buffer). Auto-detected up to `1024` MiB by default.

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
- [`src/gpu/kernels/`](src/gpu/kernels/README.md) — CubeCL GPU# pysearch
