//! Target selection: every supported triple produces its own object format,
//! and anything else is refused with an error (never compiled with another
//! platform's conventions). These tests only write objects, so they run on
//! any host.

const IR: &str = r#"
decl @ext(i64) -> i64 import
data @tl local tls align 8 = "\07\00\00\00\00\00\00\00"
func @f(i64) -> i64 export {
block0(v0: i64):
  v1 = tls_addr @tl
  v2 = load.i64 v1
  v3 = call @ext(v2)
  v4 = iadd v3, v0
  return v4
}
"#;

fn compile(triple: &str) -> Result<Vec<u8>, forge::Error> {
    let m = forge::ir::parse::parse_module(IR).unwrap();
    let opts = forge::CompileOptions { triple: triple.to_string(), verify: true, threads: 1, ..Default::default() };
    forge::compile_module(m, &opts)
}

#[test]
fn darwin_writes_macho() {
    for t in ["aarch64-apple-darwin", "arm64-apple-macosx11.0.0"] {
        let obj = compile(t).unwrap();
        assert_eq!(&obj[..4], [0xcf, 0xfa, 0xed, 0xfe], "{t}");
    }
}

#[test]
fn linux_writes_elf() {
    for t in ["aarch64-unknown-linux-gnu", "aarch64-unknown-linux-musl"] {
        let obj = compile(t).unwrap();
        assert_eq!(&obj[..4], b"\x7fELF", "{t}");
        // ELFCLASS64, little endian, ET_REL, EM_AARCH64.
        assert_eq!((obj[4], obj[5], obj[16], obj[18]), (2, 1, 1, 183), "{t}");
    }
}

#[test]
fn x86_64_linux_writes_elf() {
    let t = "x86_64-unknown-linux-gnu";
    let obj = compile(t).unwrap();
    assert_eq!(&obj[..4], b"\x7fELF", "{t}");
    // ELFCLASS64, little endian, ET_REL, EM_X86_64.
    assert_eq!((obj[4], obj[5], obj[16], obj[18]), (2, 1, 1, 62), "{t}");
    // The thread-local is reached through `__tls_get_addr` (general dynamic).
    let find = |n: &[u8]| obj.windows(n.len()).any(|w| w == n);
    assert!(find(b"__tls_get_addr\0") && find(b".eh_frame\0") && !find(b"_ext\0"), "{t}");
}

#[test]
fn unsupported_targets_are_refused() {
    for t in ["aarch64-unknown-none", "aarch64-unknown-freebsd", "aarch64-unknown-uefi", "riscv64gc-unknown-linux-gnu", "wasm32-unknown-unknown"] {
        let err = match forge::lookup_isa(t) {
            Ok(_) => panic!("{t} was accepted"),
            Err(e) => e.to_string(),
        };
        assert!(err.contains("unsupported") || err.contains("not supported"), "{t}: {err}");
        assert!(compile(t).is_err(), "{t}");
    }
}

#[test]
fn windows_is_opt_in() {
    // Its output has never been run: refused unless explicitly enabled.
    if std::env::var("FORGE_EXPERIMENTAL_WINDOWS").is_ok() {
        return;
    }
    let err = compile("aarch64-pc-windows-msvc").unwrap_err().to_string();
    assert!(err.contains("experimental") && err.contains("FORGE_EXPERIMENTAL_WINDOWS"), "{err}");
}
