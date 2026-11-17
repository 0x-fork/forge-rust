#!/usr/bin/env bash
# NDK link check. Build the release plugin and forge-tool first.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
bin=$(cd "${FORGE_BIN_DIR:-$root/target/release}" && pwd)
ndk=$(cd "${ANDROID_NDK_BIN:?set ANDROID_NDK_BIN to the NDK LLVM bin directory}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"

cat > Cargo.toml <<'EOF'
[package]
name = "forge_android_abi"
version = "0.1.0"
edition = "2024"

[lib]
path = "lib.rs"
crate-type = ["cdylib"]
EOF

cat > lib.rs <<'EOF'
#![feature(thread_local)]

use std::cell::Cell;

#[thread_local]
static STATE: Cell<u32> = const { Cell::new(37) };

#[unsafe(no_mangle)]
pub extern "C" fn forge_android_abi(value: u32) -> u32 {
    STATE.replace(value)
}
EOF

export CARGO_TARGET_DIR="$out/target"
export CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER="$ndk/aarch64-linux-android29-clang"
export FORGE_BACKEND="$bin/librustc_codegen_forge.dylib"
export FORGE_HOME="$out/home"
export FORGE_DUMP_IR=1 FORGE_DUMP_FILTER=forge_android_abi
if ! "$bin/forge" build --offline --release --target aarch64-linux-android -vv > compile.log 2>&1; then
    cat compile.log
    exit 1
fi

# Confirm that Forge produced the linked object.
if ! grep -Fq 'func @forge_android_abi(' compile.log; then
    cat compile.log
    exit 1
fi
so=target/aarch64-linux-android/release/libforge_android_abi.so
"$ndk/llvm-readelf" --file-header --program-headers --relocations "$so" > elf.txt
grep -Eq 'Machine: +AArch64' elf.txt
grep -Eq '^ +TLS +' elf.txt
grep -Fq R_AARCH64_TLSDESC elf.txt
echo "aarch64-linux-android passed (API 29, native TLS)"
