# Forge

A compiler backend for Rust, written in Rust, that replaces LLVM inside
`rustc`. It only compiles Rust (through rustc's MIR), which keeps every layer
small: ~42k lines for the IR, optimizer, AArch64 code generator, Mach-O
writer and the rustc plugin. See [ARCHITECTURE.md](ARCHITECTURE.md).

Target today: `aarch64-apple-darwin`. The IR, optimizer, register allocator
and rustc frontend are target-independent; a new target is a new
`forge-<isa>` crate implementing `TargetIsa` (+ an object format in
`forge-object` if needed).

## Use it

```sh
# 1. build the plugin (needs the nightly in rust-toolchain.toml + rustc-dev)
~/.cargo/bin/cargo +nightly build --release -p rustc_codegen_forge

# 2. build any crate with it (panics abort: unwinding isn't supported yet)
RUSTFLAGS="-Zcodegen-backend=$PWD/target/release/librustc_codegen_forge.dylib -Cpanic=abort" \
  cargo +nightly build --release --target aarch64-apple-darwin
```

Passing `--target` keeps build scripts and proc-macros on LLVM (they run
inside the compiler). Debug knobs: `FORGE_DUMP_IR=1` (+ `FORGE_DUMP_FILTER`),
`FORGE_VERIFY=1`, `FORGE_OPT=0..3`, `FORGE_TIME=1`, `FORGE_PRINT_AFTER=<pass>`,
`FORGE_VECTORIZE=0`, `FORGE_NO_VECTOR_SIMD=1`, `FORGE_PRINT_FUNC=<substr>`
(limits `FORGE_PRINT_AFTER`), `FORGE_NO_CRATE_OPT=1` (optimize each CGU
alone), `FORGE_NO_TAIL_CALLS=1`, `FORGE_INLINE_THRESHOLD=<n>`.

## Results (Apple M4 Pro, CPU time, vs LLVM from the same nightly)

Measured on a busy machine (load average 40–70), so numbers are CPU time
(user+sys), best of 3–5 runs. Expect ±10% noise.

### Compile time

| what | LLVM | Forge | speedup |
|---|---:|---:|---:|
| `regex-automata` crate, -O0 (rustc CPU) | 1.99 s | 1.16 s | **1.7×** |
| `regex-automata` crate, -O3 (rustc CPU) | 8.63 s | 1.93 s | **4.5×** |
| `syn` + deps, `cargo build --release` (CPU / wall) | 15.3 s / 12.3–13.0 s | 4.0 s / 5.7–5.9 s | **3.8× / 2.1–2.3×** |
| `syn` + deps, `cargo build` (dev) (CPU / wall) | 4.2 s / 6.6 s | 2.9 s / 5.5 s | 1.4× / 1.2× |
| `regex`+`serde_json`, `cargo build --release` (CPU / wall) | 23.2 s / 8.7 s | 11.8 s / 6.4 s | 2.0× / 1.3× |

All numbers include rustc's own frontend (parsing, type checking, borrow
checking, MIR), which is identical for both backends. Forge's code
generation is roughly 5× faster than LLVM's, so Forge's release builds
cost about the same as LLVM's debug builds. Wall-clock gains on whole
projects are smaller: proc-macros are still built by LLVM, and Apple's
linker is the largest remaining fixed cost.

### Runtime (-O3, single-file benchmarks in `bench/programs`)

| program | Forge / LLVM runtime |
|---|---:|
| binary_trees | 0.83–0.99× |
| hashmap | 0.90–0.97× |
| matmul | 0.99–1.06× |
| spectral_norm | 1.03–1.05× |
| mandelbrot | 1.04–1.06× |
| nbody | 1.09–1.21× |
| fannkuch | 1.09–1.13× |
| sieve | 1.10–1.16× |
| strings | 1.19–1.20× |
| sort | 1.19–1.26× (pivot hoisted via readonly `&T` args) |
| **geometric mean** | **≈1.07×** |

Ranges are two runs, each best of 3–5.

Every program prints byte-identical output to the LLVM build, and the ABI
interop test (Forge code ↔ LLVM-compiled library) passes at -O0 and -O3.

**Vectorization.** The optimizer has a loop vectorizer (`loop_vectorize`:
innermost counted loops, unit-stride accesses, runtime overlap checks,
integer reductions) and an SLP vectorizer (`slp`: consecutive stores,
loop-carried value pairs, pairwise sums). Both are on at O2/O3 and cost
<1% of optimizer time (`FORGE_VECTORIZE=0` disables them). Portable SIMD
and `core::arch` NEON intrinsics lower to NEON instructions instead of
lane-by-lane emulation (`FORGE_NO_VECTOR_SIMD=1` restores the emulation);
that is what makes `hashmap` (hashbrown's NEON groups) faster than LLVM.

### Runtime on real crates (-O3)

| workload | LLVM | Forge | Forge / LLVM |
|---|---:|---:|---:|
| `syn`: parse + print 11 MB of Rust (CPU cycles, min of 7) | 3.85–3.98 G | 3.53 G | **0.89–0.92×: Forge is faster** (instructions 18.2 G / 15.5 G: 0.85×) |
| `syn` (CPU time, min of 7, machine loaded) | 1.23 s | 1.12 s | ~0.91× |
| `regex` + `serde_json` (bench/realworld) | 0.011 s | 0.014 s | ~1.3× (too short to be precise) |

Outputs are identical. Cycles and instructions come from `/usr/bin/time -l`;
they move far less than CPU time on the loaded machine. `syn` went from
1.63× LLVM's cycles to ~0.92× with these changes, measured one by one:

| change | syn cycles vs LLVM |
|---|---:|
| before | 1.63× |
| crate-wide optimization (CGUs linked into one module, so inlining crosses them like LLVM's local ThinLTO) | 1.42× |
| `memcmp` of a constant length → loads; equality propagation (`len == 8` makes `memcmp(.., len)` constant) | 1.29× |
| tail calls (`b` instead of `bl` + `ret`: 236 → 1242 in syn) | 1.24× |
| niche-discriminant compare folds, `branch_dup`, if-conversion of covered loads, readonly `&T` arguments | ~1.22× (−2% instructions) |
| SROA no longer stores never-written fields back when a slot escapes (zero stores to the stack: 13 187 → 908) | −1.4% cycles |
| full unrolling of pointer loops over constant tables with early exits (proc-macro2's `["r\"", "r#\"", ..].iter().any(starts_with)`, run per identifier; that pattern alone: 11× faster) | −2.9% cycles |
| `assume(ub_checks)` blocks become unreachable when checks are off (release kept 145 precondition panics) | −1.5% instructions, cycles flat |
| `memcpyopt`: values moved through temporaries are copied once, results are built in place in the return slot (memcpy calls 1314 → 732) | −1.7% instructions, ~−2% cycles |
| constant `memcpy`/`memset` inlined up to 256 bytes (was 128) | −1.2% instructions |
| `bool` loads carry their 0/1 range; `deadloop` deletes side-effect-free strided walks whose result is unused (LLVM cannot: no forward-progress guarantee in Rust) | −0.35% instructions |
| `tagsplit` (clone the region below a merge per constant enum tag) + `heapfwd` (a heap copy that is only read, null-tested and freed reads its source instead: no `__rust_alloc`/`memcpy`/`__rust_dealloc`). syn's `peek_keyword` cloned the `Ident` under the cursor for every keyword peek; LLVM keeps that clone | **−19% cycles, −21% instructions: 0.98× LLVM** |
| jump threading on equalities known from dominating tests (`match s.as_str()` re-tested the length before each of ~50 keywords) | −1.4% instructions, ~−3% cycles |
| loop constants hoisted only above call-free loops | −1.5% instructions |
| two-sided range checks merged into one `(x - lo) ule (hi - lo)` | neutral |
| loops walking constant data (`"&&".chars()` in `peek_punct`, inlined ~270×) peeled with constant folding until they disappear | −2.6% instructions, ~−3% cycles, −4% code |
| the threading above also runs late (after unrolling) | −0.5% instructions, ~−1% cycles |

Forge now executes 15% fewer instructions than LLVM on `syn`, mostly
because it does not make the clones LLVM makes (time spent in `malloc` and
`free`: 303 → 161 profile samples). What LLVM still does better is spread
out, e.g. the lexer's `token_stream` (37 vs 28 samples).
Register allocation is not the bottleneck it looked like: most of the
"8× more stack stores" were the SROA zero stores above, and moving spill
stores from definitions to the (less frequent) places where a value
leaves its register, by a loop-depth frequency estimate, removed stores
from hot loops without a measurable gain (Apple cores absorb them). More
inlining does not help (thresholds 200 and 400 are slower), and neither
does less: halving the threshold for callees with loops shrinks syn's
code 16% but costs 4% more instructions. The sort benchmarks would also
benefit from `noalias` on `&mut` arguments (stores into a scratch buffer
currently block hoisting loads from the slice).

## Reproduce

```sh
bench/run.py --opt 3              # runtime + compile time, 10 programs
bench/run.py --dir tests/rust     # correctness programs
tests/run_interop.sh              # Forge <-> LLVM ABI interop
bench/compile.py                  # syn, dev + release, both backends
bench/compile.py --crate bench/realworld --run-args
CARGO_TARGET_DIR=target-backend-nightly ~/.cargo/bin/cargo +nightly test --release \
  -p forge-ir -p forge-opt -p forge-interp -p forge-codegen -p forge-aarch64 -p forge-object -p forge
```

## Not supported yet

* Unwinding (`panic=unwind`): use `-Cpanic=abort`.
* Vectorization of float reductions (would reorder sums: Rust has no
  fast-math), strided or early-exit loops. Only the common
  `llvm.aarch64.neon.*` intrinsic families are supported; 32-byte and
  larger SIMD types are emulated lane by lane.
* Inline assembly beyond comment-only templates and a few hints
  (`nop`/`yield`/`isb`/`dmb`); `global_asm!`, naked functions.
* f16/f128, debug info, LTO, C-variadic function definitions.
* Targets other than aarch64-apple-darwin.
