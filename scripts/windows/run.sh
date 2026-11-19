#!/usr/bin/env bash
# Execute Windows ARM64 Rust programs and compare them with LLVM on the
# same runner. Requires the target std and a linker with real CRT/SDK libs.
set -eo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
rustc=("$HOME/.cargo/bin/rustc" +nightly)
target=aarch64-pc-windows-msvc
host=$("${rustc[@]}" -vV | awk '/^host:/ {print $2}')
plugin_name=$("${rustc[@]}" --print file-names --crate-type dylib --crate-name rustc_codegen_forge - </dev/null)
plugin=${FORGE_BACKEND:-"$root/target-plugin/release/$plugin_name"}
out=$(mktemp -d "${TMPDIR:-/tmp}/forge-windows.XXXXXX")
trap 'rm -rf "$out"' EXIT
runner=()
if [[ -n ${WINDOWS_RUNNER:-} ]]; then
    runner=("$WINDOWS_RUNNER")
elif [[ $host != "$target" ]]; then
    runner=(wine)
fi
linker=()
if [[ -n ${WINDOWS_LINKER:-} ]]; then
    linker=("-Clinker=$WINDOWS_LINKER")
fi
export FORGE_EXPERIMENTAL_WINDOWS=1
for name in hello arith semantics regress simd platform collections atomic128; do
    for backend in llvm forge; do
        flags=()
        if [[ $backend == forge ]]; then flags=("-Zcodegen-backend=$plugin"); fi
        "${rustc[@]}" --edition=2021 --target "$target" -O -Cpanic=abort \
            "${linker[@]}" "${flags[@]}" "$root/tests/rust/$name.rs" -o "$out/$name-$backend.exe"
        "${runner[@]}" "$out/$name-$backend.exe" > "$out/$backend.out"
        test -s "$out/$backend.out"
    done
    diff -u "$out/llvm.out" "$out/forge.out"
    echo "$target: $name matches LLVM"
done
