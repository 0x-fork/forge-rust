#!/bin/sh
# End-to-end test of the libraries `forge` compiles without native code
# (the plugin's "libraries without native code", lto.rs): a plain rlib of
# the target side of a release build is a stub next to its module, and
# everything that links it without the whole-program step still gets the
# code.
#
#   tests/run_forge_lazy_libs.sh [path/to/forge] [path/to/librustc_codegen_forge.dylib]
#
# Apple Arm64 host. Works in a temporary directory with its own store.

set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FORGE=${1:-$ROOT/target-plugin/release/forge}
export FORGE_BACKEND=${2:-$ROOT/target-plugin/release/librustc_codegen_forge.dylib}
CARGO="$HOME/.cargo/bin/cargo +nightly"
TRIPLE=aarch64-apple-darwin
T=$(mktemp -d "${TMPDIR:-/tmp}/forge-lazy-test.XXXXXX")
T=$(cd "$T" && pwd -P)
export FORGE_HOME=$T/home
unset RUSTFLAGS CARGO_TARGET_DIR RUSTC_WRAPPER FORGE_LTO FORGE_LAZY_LIBS
trap 'rm -rf "$T"' EXIT
[ -x "$FORGE" ] || { echo "no forge binary at $FORGE"; exit 2; }
[ -f "$FORGE_BACKEND" ] || { echo "no plugin at $FORGE_BACKEND"; exit 2; }

fails=0
check() { # check <name> <expected> <actual>
  if [ "$2" = "$3" ]; then echo "ok    $1"; else echo "FAIL  $1: expected '$2', got '$3'"; fails=$((fails + 1)); fi
}
contains() { # contains <name> <needle> <haystack>
  case "$3" in *"$2"*) echo "ok    $1" ;; *) echo "FAIL  $1: '$2' not in: $3"; fails=$((fails + 1)) ;; esac
}
# stubs <deps dir>: the crates whose rlib is a stub, sorted, on one line.
stubs() {
  find "$1" -name 'lib*.rlib' -not -path '*/.forge-ids/*' 2>/dev/null | while read -r r; do
    if nm "$r" 2>/dev/null | grep -q __forge_deferred_native_code_; then basename "$r" | sed 's/^lib//; s/-.*//'; fi
  done | sort | tr '\n' ' ' | sed 's/ $//'
}

W=$T/ws
mkdir -p $W/app/src $W/base/src $W/mid/src $W/mid/tests $W/shim/src $W/arch/src $W/mac/src $W/hostdep/src $W/both/src
cat > $W/Cargo.toml <<'EOF'
[workspace]
members = ["app", "base", "mid", "shim", "arch", "mac", "hostdep", "both"]
resolver = "2"
EOF
pkg() { # pkg <name> <deps lines> [lib lines]
  printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2021"\n%s\n[dependencies]\n%s\n' "$1" "${3:-}" "$2" > $W/$1/Cargo.toml
}
pkg base ""
cat > $W/base/src/lib.rs <<'EOF'
use std::sync::atomic::{AtomicU32, Ordering};
pub static COUNTER: AtomicU32 = AtomicU32::new(40);
#[no_mangle]
pub extern "C" fn base_bump() -> u32 {
    COUNTER.fetch_add(1, Ordering::Relaxed) + 1
}
#[inline(never)]
pub fn describe(n: u32) -> String {
    let words = ["zero", "one", "two", "three"];
    words.get(n as usize).map_or_else(|| format!("#{n}"), |w| w.to_string())
}
pub fn largest<T: Ord + Copy>(v: &[T]) -> Option<T> {
    v.iter().copied().max()
}
pub trait Shape {
    fn area(&self) -> u64;
}
pub struct Square(pub u64);
impl Shape for Square {
    fn area(&self) -> u64 {
        self.0 * self.0
    }
}
pub fn boxed(side: u64) -> Box<dyn Shape> {
    Box::new(Square(side))
}
pub fn fails(n: u32) -> u32 {
    if n > 2 { panic!("too large: {n}") }
    n
}
EOF
pkg mid 'base = { path = "../base" }'
cat > $W/mid/src/lib.rs <<'EOF'
/// ```
/// assert_eq!(mid::summary(2), "two/9/7");
/// ```
pub fn summary(n: u32) -> String {
    format!("{}/{}/{}", base::describe(n), base::boxed(3).area(), base::largest(&[3, 7, 5]).unwrap())
}
#[cfg(test)]
mod tests {
    #[test]
    fn unit() {
        assert_eq!(super::summary(9), "#9/9/7");
        assert!(std::panic::catch_unwind(|| base::fails(3)).is_err());
    }
}
EOF
cat > $W/mid/tests/it.rs <<'EOF'
#[test]
fn integration() {
    assert_eq!(mid::summary(1), "one/9/7");
    assert_eq!(base::base_bump(), 41);
}
EOF
pkg app 'mid = { path = "../mid" }
base = { path = "../base" }
mac = { path = "../mac" }'
cat > $W/app/src/main.rs <<'EOF'
fn main() {
    println!("{} {} {} {}", mid::summary(2), base::base_bump(), base::describe(7), mac::answer!());
}
EOF
pkg shim 'mid = { path = "../mid" }' '[lib]
crate-type = ["cdylib"]'
cat > $W/shim/src/lib.rs <<'EOF'
#[no_mangle]
pub extern "C" fn shim_len() -> u32 {
    mid::summary(3).len() as u32
}
EOF
pkg arch 'mid = { path = "../mid" }
base = { path = "../base" }' '[lib]
crate-type = ["staticlib"]'
cat > $W/arch/src/lib.rs <<'EOF'
#[no_mangle]
pub extern "C" fn arch_len() -> u32 {
    mid::summary(0).len() as u32 + base::base_bump()
}
EOF
pkg both 'base = { path = "../base" }' '[lib]
crate-type = ["cdylib", "rlib"]'
cat > $W/both/src/lib.rs <<'EOF'
#[no_mangle]
pub extern "C" fn both_len() -> u32 {
    base::describe(1).len() as u32
}
EOF
pkg hostdep ""
cat > $W/hostdep/src/lib.rs <<'EOF'
pub fn text() -> String {
    (6 * 7).to_string()
}
EOF
pkg mac 'hostdep = { path = "../hostdep" }' '[lib]
proc-macro = true'
cat > $W/mac/src/lib.rs <<'EOF'
use proc_macro::TokenStream;
#[proc_macro]
pub fn answer(_: TokenStream) -> TokenStream {
    hostdep::text().parse().unwrap()
}
EOF
cat > $W/main.c <<'EOF'
#include <stdio.h>
unsigned arch_len(void);
int main(void) { printf("%u\n", arch_len()); return 0; }
EOF
WANT="two/9/7 41 #7 42"

cd $W
D=$W/target/$TRIPLE/release

# --- the whole-program build: stubs, and the same executable as without them
log=$(FORGE_LAZY_LIBS=0 $FORGE build --release --target $TRIPLE -p app 2>&1); check "build with FORGE_LAZY_LIBS=0" 0 $?
check "... no stub" "" "$(stubs $D)"
check "... runs" "$WANT" "$($D/app)"
cp $D/app $T/app-eager
log=$($FORGE build --release --target $TRIPLE -p app 2>&1); check "forge build --release --target" 0 $?
check "the target side's plain rlibs are stubs" "base mid" "$(stubs $D)"
check "the host side's are not (the proc-macro links them)" "" "$(stubs $W/target/release)"
check "the executable runs" "$WANT" "$($D/app)"
check "... and is the same file" "$(md5 -q $T/app-eager)" "$(md5 -q $D/app)"

# --- what links the stubs without the whole-program step
log=$($FORGE build --release --target $TRIPLE -p shim -p arch -p both 2>&1); st=$?; check "a cdylib, a staticlib and a cdylib+rlib above stubs build" 0 $st
[ $st = 0 ] || echo "$log" | tail -30
check "... a library with another form keeps its code" "base mid" "$(stubs $D)"
check "the cdylib has the code" 9 "$(/usr/bin/python3 -c "import ctypes; print(ctypes.CDLL('$D/libshim.dylib').shim_len())" 2>&1)"
check "the cdylib+rlib has the code" 3 "$(/usr/bin/python3 -c "import ctypes; print(ctypes.CDLL('$D/libboth.dylib').both_len())" 2>&1)"
cc -o $T/cmain $W/main.c $D/libarch.a 2>$T/cc.log; check "the staticlib links into a C program" 0 $?
check "... which runs" 49 "$($T/cmain 2>&1)"
kept=$(find $D -name '*.forge-native-*.o' | wc -l | tr -d ' ')
check "the native objects are kept next to the modules" 2 "$kept"
log=$($FORGE test --release --target $TRIPLE -p mid 2>&1); st=$?
check "unit, integration and doc tests above stubs pass" 0 $st
[ $st = 0 ] || echo "$log" | tail -20
contains "... the unit test ran" "test tests::unit ... ok" "$log"
contains "... the integration test ran" "test integration ... ok" "$log"
contains "... the doc test ran" "test mid/src/lib.rs - summary (line 1) ... ok" "$log"

# --- an executable that does not take the whole-program step
log=$(FORGE_LTO_ONLY=nothing $FORGE build --release --target $TRIPLE -p app 2>&1); check "an executable that links none of the modules builds" 0 $?
check "... its libraries are still stubs" "base mid" "$(stubs $D)"
check "... and runs" "$WANT" "$($D/app)"

# --- an executable LLVM links: the libraries are compiled whole
log=$(FORGE_TEST_PANIC=app $FORGE build --release --target $TRIPLE -p app 2>&1); check "an executable the plugin panics on builds" 0 $?
contains "... with LLVM" "using LLVM for that crate" "$log"
check "... in two attempts: the one that panics, the one with whole libraries" 1 "$(echo "$log" | grep -c 'could not compile `app`')"
check "... its libraries have their code" "" "$(stubs $D)"
check "... and it runs" "$WANT" "$($D/app)"
log=$(FORGE_TEST_PANIC=app $FORGE build --release --target $TRIPLE -p app 2>&1); check "the next build too" 0 $?
check "... in one attempt" 0 "$(echo "$log" | grep -c 'could not compile')"
check "... without stubs" "" "$(stubs $D)"
check "... and it runs" "$WANT" "$($D/app)"

# (That is remembered for the directory: forget it for what follows.)
notes=$(ls $FORGE_HOME/store/v1/eager 2>/dev/null | wc -l | tr -d ' ')
check "the directory is noted as one that keeps whole libraries" 1 "$notes"
rm -rf $FORGE_HOME/store/v1/eager

# --- without --target: the libraries are shared with the host side, and
# --- what a proc-macro (LLVM's) links is checked when it is compiled
rm -rf $W/target
log=$($FORGE build --release -p app 2>&1); check "forge build --release without --target (unwinding)" 0 $?
check "... the target side's plain rlibs are stubs, the proc-macro's dependency is not (compiled without optimization)" "base mid" "$(stubs $W/target/release)"
check "... runs" "$WANT" "$($W/target/release/app)"
# The host side optimized too: the proc-macro (LLVM's) would link a stub.
rm -rf $W/target
printf '\n[profile.release.build-override]\nopt-level = 3\n' >> $W/Cargo.toml
log=$($FORGE build --release -p app 2>&1); st=$?
check "a proc-macro above an optimized library builds" 0 $st
[ $st = 0 ] || echo "$log" | tail -20
contains "... forge says why it builds again" 'forge: `mac` is linked by LLVM' "$log"
check "... no stub is left" "" "$(stubs $W/target/release)"
check "... runs" "$WANT" "$($W/target/release/app)"
log=$($FORGE build --release -p app 2>&1); check "the next build too" 0 $?
case "$log" in *"is linked by LLVM"*) echo "FAIL  ... without building twice"; fails=$((fails + 1)) ;; *) echo "ok    ... without building twice" ;; esac
check "... no stub" "" "$(stubs $W/target/release)"
sed -i '' '/build-override/,$d' $W/Cargo.toml
rm -rf $FORGE_HOME/store/v1/eager

# --- no stub without forge's wrapper, or outside the automatic mode
rm -rf $W/target
log=$(FORGE_LTO=auto RUSTFLAGS="-Zcodegen-backend=$FORGE_BACKEND" $CARGO build --release --target $TRIPLE -p app 2>&1); check "plain cargo with the plugin and FORGE_LTO=auto" 0 $?
check "... no stub" "" "$(stubs $D)"
check "... runs" "$WANT" "$($D/app)"
rm -rf $W/target
log=$(FORGE_LTO=1 $FORGE build --release --target $TRIPLE -p app 2>&1); check "FORGE_LTO=1" 0 $?
check "... no stub" "" "$(stubs $D)"
rm -rf $W/target
log=$($FORGE build --target $TRIPLE -p app 2>&1); check "a debug build" 0 $?
check "... no stub" "" "$(stubs $W/target/$TRIPLE/debug)"

echo
if [ $fails = 0 ]; then echo "all lazy-library tests passed"; else echo "$fails FAILED"; exit 1; fi
