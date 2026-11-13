#!/bin/sh
# ABI interop: lib.rs compiled by LLVM, main.rs compiled by LLVM (reference) and by Forge.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
PLUGIN=${PLUGIN:-$ROOT/target-plugin/release/librustc_codegen_forge.dylib}
OUT=${OUT:-$ROOT/bench/out/interop}
OPT=${OPT:-3}
RUSTC="$HOME/.cargo/bin/rustc +nightly --edition=2021 -Copt-level=$OPT -Cpanic=abort"
mkdir -p "$OUT"
$RUSTC --crate-type=rlib --crate-name interop_lib "$ROOT/tests/interop/lib.rs" -o "$OUT/libinterop_lib.rlib"
$RUSTC --extern interop_lib="$OUT/libinterop_lib.rlib" "$ROOT/tests/interop/main.rs" -o "$OUT/main.llvm"
$RUSTC -Zcodegen-backend="$PLUGIN" --extern interop_lib="$OUT/libinterop_lib.rlib" "$ROOT/tests/interop/main.rs" -o "$OUT/main.forge"
"$OUT/main.llvm" > "$OUT/llvm.txt"
"$OUT/main.forge" > "$OUT/forge.txt"
if cmp -s "$OUT/llvm.txt" "$OUT/forge.txt"; then echo "interop: OK ($(wc -l < "$OUT/llvm.txt") lines match)"; else echo "interop: MISMATCH"; diff "$OUT/llvm.txt" "$OUT/forge.txt"; exit 1; fi
