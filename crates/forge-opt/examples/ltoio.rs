//! Times reading and writing a whole-program module (`lib*.forge-lto`).
//! `cargo run --release --example ltoio -- libfoo.forge-lto [reps [out]]`
//! Prints, for parsing and for printing, the minimum wall time and the
//! minimum CPU time (user + system, all threads) over the repetitions;
//! writes the printed module to `out`.
use std::time::Instant;

#[path = "common/cputime.rs"]
mod cputime;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let bytes = std::fs::read(&args[1]).and_then(forge_ir::sidecar::decode).expect("cannot read the module");
    let text = String::from_utf8(bytes).expect("invalid module text");
    let reps: usize = args.get(2).and_then(|r| r.parse().ok()).unwrap_or(5);
    // Header: `forge-lto 1 <private names> <asm names> <level>`, then the names.
    let (header, mut rest) = text.split_once('\n').unwrap();
    let counts: Vec<usize> = header.split_whitespace().skip(2).take(2).map(|c| c.parse().unwrap()).collect();
    for _ in 0..counts[0] + counts[1] {
        rest = rest.split_once('\n').unwrap().1;
    }
    let mut best = [f64::MAX; 4];
    let mut printed = String::new();
    for _ in 0..reps {
        let (t, c) = (Instant::now(), cputime::user_cpu());
        let m = forge_ir::parse::parse_module(rest).expect("parse error");
        best[0] = best[0].min(t.elapsed().as_secs_f64());
        best[1] = best[1].min(cputime::user_cpu() - c);
        let (t, c) = (Instant::now(), cputime::user_cpu());
        printed = forge_ir::print::module_to_string(&m);
        best[2] = best[2].min(t.elapsed().as_secs_f64());
        best[3] = best[3].min(cputime::user_cpu() - c);
    }
    if let Some(out) = args.get(3) {
        std::fs::write(out, &printed).expect("cannot write the printed module");
    }
    println!(
        "{} MB: parse wall {:.1} ms cpu {:.1} ms; print wall {:.1} ms cpu {:.1} ms",
        rest.len() / 1_000_000,
        best[0] * 1e3,
        best[1] * 1e3,
        best[2] * 1e3,
        best[3] * 1e3
    );
}
