#!/bin/sh
# AArch64 structured loads and stores compared with LLVM.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
PLUGIN=${PLUGIN:-$ROOT/target-plugin/release/librustc_codegen_forge.dylib}
OUT=$(mktemp -d "${TMPDIR:-/tmp}/forge-neon-structured.XXXXXX")
trap 'rm -rf "$OUT"' EXIT HUP INT TERM
TARGET=${TARGET:-aarch64-apple-darwin}
mkdir -p "$OUT"
for opt in ${OPTS:-0 1 2 3}; do
    for backend in llvm forge; do
        set --
        [ "$backend" = llvm ] || set -- "-Zcodegen-backend=$PLUGIN"
        "$HOME/.cargo/bin/rustc" +nightly --edition=2021 --target "$TARGET" -Copt-level="$opt" "$@" \
            "$ROOT/tests/rust/neon_structured.rs" -o "$OUT/$backend-$opt"
        "$OUT/$backend-$opt" > "$OUT/$backend-$opt.txt"
    done
    cmp "$OUT/llvm-$opt.txt" "$OUT/forge-$opt.txt"
    echo "NEON structured memory $TARGET O$opt: LLVM and Forge match"
done
