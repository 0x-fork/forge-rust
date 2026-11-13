//! Shared helpers for end-to-end tests: compile Forge IR text to an object
//! file, link it with a C driver using the system `cc`, run, capture output.

#![allow(dead_code)]

pub mod reference;

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

pub fn have_cc() -> bool {
    Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success())
}

static COUNTER: AtomicUsize = AtomicUsize::new(0);

pub fn tmpdir() -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("forge-e2e");
    std::fs::create_dir_all(&d).unwrap();
    d
}

pub fn compile_ir(ir: &str, opt: forge::OptLevel) -> Vec<u8> {
    let m = forge::ir::parse::parse_module(ir).unwrap_or_else(|e| panic!("parse error: {e}\n{ir}"));
    forge::ir::verify::verify_module(&m).unwrap_or_else(|e| panic!("verify error: {e}\n{ir}"));
    let opts = forge::CompileOptions { opt_level: opt, verify: true, threads: 1, ..Default::default() };
    forge::compile_module(m, &opts).unwrap_or_else(|e| panic!("compile error: {e}"))
}

/// Compiles `ir`, links it with the C program `c_src`, runs it and returns
/// stdout. Panics (with the disassembly) if the program fails.
pub fn run(name: &str, ir: &str, c_src: &str) -> String {
    run_opt(name, ir, c_src, forge::OptLevel::O0)
}

pub fn run_opt(name: &str, ir: &str, c_src: &str, opt: forge::OptLevel) -> String {
    run_lang(name, ir, c_src, opt, "c")
}

/// Like [`run`] with a C++ driver (compiled with `c++`).
pub fn run_cpp(name: &str, ir: &str, src: &str) -> String {
    run_lang(name, ir, src, forge::OptLevel::O0, "cpp")
}

fn run_lang(name: &str, ir: &str, c_src: &str, opt: forge::OptLevel, ext: &str) -> String {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = tmpdir();
    let tag = format!("{name}-{}-{n}", std::process::id());
    let obj = dir.join(format!("{tag}.o"));
    let csrc = dir.join(format!("{tag}.{ext}"));
    let exe = dir.join(format!("{tag}.exe"));
    std::fs::write(&obj, compile_ir(ir, opt)).unwrap();
    std::fs::write(&csrc, c_src).unwrap();
    let out = Command::new(if ext == "c" { "cc" } else { "c++" })
        .args(["-O1", "-w", "-o"])
        .arg(&exe)
        .arg(&csrc)
        .arg(&obj)
        .output()
        .expect("running cc");
    if !out.status.success() {
        panic!("link failed for {name}:\n{}\n{}", String::from_utf8_lossy(&out.stderr), disasm(&obj));
    }
    let res = Command::new(&exe).output().expect("running test program");
    if !res.status.success() {
        panic!(
            "{name}: program failed ({:?})\nstdout:\n{}\nstderr:\n{}\n{}",
            res.status,
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr),
            disasm(&obj)
        );
    }
    let _ = std::fs::remove_file(&exe);
    String::from_utf8(res.stdout).unwrap()
}

pub fn objdump() -> Option<PathBuf> {
    let home = std::env::var("HOME").ok()?;
    let p = PathBuf::from(home).join(".rustup/toolchains/nightly-aarch64-apple-darwin/lib/rustlib/aarch64-apple-darwin/bin/llvm-objdump");
    p.exists().then_some(p)
}

pub fn disasm(obj: &std::path::Path) -> String {
    match objdump() {
        Some(od) => Command::new(od)
            .args(["-d", "-r", "--no-show-raw-insn"])
            .arg(obj)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
            .unwrap_or_default(),
        None => String::new(),
    }
}

/// Disassembles compiled IR (for codegen-quality assertions).
pub fn disasm_ir(ir: &str) -> String {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let obj = tmpdir().join(format!("dis-{}-{n}.o", std::process::id()));
    std::fs::write(&obj, compile_ir(ir, forge::OptLevel::O0)).unwrap();
    disasm(&obj)
}

#[macro_export]
macro_rules! require_cc {
    () => {
        if !common::have_cc() {
            eprintln!("skipping: no C compiler");
            return;
        }
    };
}
