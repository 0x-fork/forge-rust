#!/bin/sh
# SSE conversions with every MXCSR rounding mode, invalid inputs and upper lanes.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
PLUGIN=${PLUGIN:-$ROOT/target-plugin/release/librustc_codegen_forge.dylib}
OUT=${OUT:-$ROOT/target-tests/sse-convert}
TARGET=${TARGET:-x86_64-apple-darwin}
mkdir -p "$OUT"
for opt in ${OPTS:-0 1 2 3}; do
    for backend in llvm forge; do
        set --
        [ "$backend" = llvm ] || set -- "-Zcodegen-backend=$PLUGIN"
        "$HOME/.cargo/bin/rustc" +nightly --edition=2021 --target "$TARGET" -Copt-level="$opt" "$@" \
            "$ROOT/tests/rust/simd_convert_x86.rs" -o "$OUT/$backend-$opt"
        "$OUT/$backend-$opt" > "$OUT/$backend-$opt.txt"
    done
    cmp "$OUT/llvm-$opt.txt" "$OUT/forge-$opt.txt"
    echo "SSE conversions $TARGET O$opt: LLVM and Forge match"
done
