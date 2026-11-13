# Forge

A compiler backend for Rust, written in Rust, that replaces LLVM inside
`rustc`. It only compiles Rust (through rustc's MIR), which keeps every layer
small: ~30k lines for the IR, optimizer, AArch64 code generator, Mach-O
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
`FORGE_VERIFY=1`, `FORGE_OPT=0..3`, `FORGE_TIME=1`, `FORGE_PRINT_AFTER=<pass>`.

## Results (Apple M4 Pro, CPU time, vs LLVM from the same nightly)

Measured on a busy machine (load average 40–70), so numbers are CPU time
(user+sys), best of 3–5 runs. Expect ±10% noise.

### Compile time

| what | LLVM | Forge | speedup |
|---|---:|---:|---:|
| `regex-automata` crate, -O0 (rustc CPU) | 1.99 s | 1.16 s | **1.7×** |
| `regex-automata` crate, -O3 (rustc CPU) | 8.63 s | 1.93 s | **4.5×** |
| `syn` + deps, `cargo build --release` (CPU / wall) | 15.3 s / 9.3 s | 3.9 s / 4.4 s | **3.9× / 2.1×** |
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
| spectral_norm | 0.99× |
| mandelbrot | 1.00× |
| binary_trees | 1.03× |
| fannkuch | 1.06× |
| strings | 1.15× |
| sieve | 1.19× |
| hashmap | 1.31× |
| nbody | 1.37× |
| sort | 1.37× |
| matmul | 2.10× |
| **geometric mean** | **≈1.23×** |

Every program prints byte-identical output to the LLVM build, and the ABI
interop test (Forge code ↔ LLVM-compiled library) passes at -O0 and -O3.
`syn` and `regex`+`serde_json` builds also produce identical output.

**Where the gap comes from:** LLVM auto-vectorizes (SLP and loop
vectorization with 2×f64 / 16×u8 NEON). Forge doesn't vectorize yet; that is
most of matmul's and nbody's gap. Scalar code is at parity on several
programs.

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
* Vectorization; SIMD intrinsics are emulated lane by lane (correct, slow).
  Only the common `llvm.aarch64.neon.*` intrinsic families are emulated.
* Inline assembly beyond comment-only templates and a few hints
  (`nop`/`yield`/`isb`/`dmb`); `global_asm!`, naked functions.
* f16/f128, debug info, LTO, C-variadic function definitions.
* Targets other than aarch64-apple-darwin.
