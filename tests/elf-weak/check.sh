#!/usr/bin/env bash
# Run on an ELF host, or set TARGET, LINKER and RUNNER for cross testing.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rustc="${RUSTC:-$HOME/.cargo/bin/rustc}"
target=${TARGET:-$("$rustc" +nightly -vV | awk '/^host:/ {print $2}')}
plugin=${FORGE_BACKEND:?set FORGE_BACKEND to the release plugin}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
args=(--target "$target" --edition 2024)
if [[ -n ${LINKER:-} ]]; then args+=("-Clinker=$LINKER"); fi
"$rustc" +nightly "${args[@]}" "$here/provider.rs" --crate-type=lib --emit=obj -o "$out/provider.o"
for opt in 0 3; do
    "$rustc" +nightly "${args[@]}" "$here/pointers.rs" "-Zcodegen-backend=$plugin" \
        "-Copt-level=$opt" "-Clink-arg=$out/provider.o" -o "$out/pointers"
    if [[ -n ${RUNNER:-} ]]; then "$RUNNER" "$out/pointers"; else "$out/pointers"; fi
    echo "$target O$opt passed absent and present weak function and data pointers"
done
