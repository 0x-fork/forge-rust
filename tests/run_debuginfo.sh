#!/bin/sh
# Debug info (line tables): tests/rust_debuginfo/panic.rs built by Forge
# with -Cdebuginfo, for each DEBUG level and both ways macOS keeps DWARF
# (in the objects, found through the linker's debug map; in a .dSYM made
# by dsymutil):
#   - the DWARF verifies (`dwarfdump --verify`);
#   - the panic's backtrace has file:line of each Forge-compiled frame;
#   - lldb resolves a breakpoint on a source line.
#
#   tests/run_debuginfo.sh
#   DEBUG="line-tables-only" tests/run_debuginfo.sh
ROOT=$(cd "$(dirname "$0")/.." && pwd)
PLUGIN=${PLUGIN:-$ROOT/target-plugin/release/librustc_codegen_forge.dylib}
OUT=${OUT:-$ROOT/bench/out/debuginfo}
DEBUG=${DEBUG:-2 line-tables-only}
RUSTC="$HOME/.cargo/bin/rustc +nightly --edition=2021"
SRC=$ROOT/tests/rust_debuginfo/panic.rs
fail=0
bad() {
    echo "FAIL $1"
    fail=1
}
for dbg in $DEBUG; do
    for split in unpacked packed; do
        d=$OUT/$dbg-$split
        rm -rf "$d"
        mkdir -p "$d"
        tag="debuginfo=$dbg split-debuginfo=$split"
        if ! (cd "$ROOT/tests/rust_debuginfo" && $RUSTC -Zcodegen-backend="$PLUGIN" -Cdebuginfo=$dbg -Csplit-debuginfo=$split panic.rs -o "$d/panic") 2>"$d/build.log"; then
            bad "$tag: build"
            continue
        fi
        if [ $split = packed ]; then
            objs=$d/panic.dSYM
        else
            objs=$(ls "$d"/*.o)
        fi
        [ -n "$objs" ] || bad "$tag: no DWARF kept"
        for o in $objs; do
            dwarfdump --verify "$o" 2>&1 | grep -q "No errors" || bad "$tag: dwarfdump --verify $o"
        done
        RUST_BACKTRACE=1 "$d/panic" >"$d/out.txt" 2>&1
        for at in panic.rs:4 panic.rs:12 panic.rs:17; do
            grep -q "at .*$at" "$d/out.txt" || bad "$tag: backtrace without $at"
        done
        if command -v lldb >/dev/null; then
            lldb -b -o "b panic.rs:12" -o "breakpoint list" "$d/panic" >"$d/lldb.txt" 2>&1
            grep -q "where = .*level1.* at panic.rs:12" "$d/lldb.txt" || bad "$tag: lldb b panic.rs:12"
        fi
        echo "ok   $tag"
    done
done
exit $fail
