//! Differential fuzzing of the vectorizers: random loop kernels and
//! straight-line code over memory, shaped like what the vectorizers look
//! for (unit-stride accesses, lane-wise arithmetic, selects, reductions)
//! plus operations they must refuse. Each program runs in the interpreter
//! before and after optimization with many trip counts and pointer offsets
//! (overlapping in both directions).

use forge_interp::progen::Rng;
use forge_interp::{Val, check_refines, run_outcome};
use forge_ir::parse::parse_module;
use forge_ir::verify::verify_module;
use forge_ir::*;
use std::fmt::Write;

use crate::*;

struct Gen {
    rng: Rng,
    out: String,
    next: u32,
}

impl Gen {
    fn v(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next)
    }
    fn line(&mut self, s: String) {
        self.out.push_str("  ");
        self.out.push_str(&s);
        self.out.push('\n');
    }
    fn ins(&mut self, rhs: String) -> String {
        let v = self.v();
        self.line(format!("{v} = {rhs}"));
        v
    }
    fn konst(&mut self, ty: Type) -> String {
        let r = &mut self.rng;
        let rhs = match ty {
            Type::F32 => {
                let x = [0.0f32, 1.0, -2.5, 0.5, 1e10, -0.0][r.below(6) as usize];
                format!("fconst.f32 {:#x}", x.to_bits())
            }
            Type::F64 => {
                let x = [0.0f64, 1.0, -2.5, 0.5, 1e300, -0.0, 3.25][r.below(7) as usize];
                format!("fconst.f64 {:#x}", x.to_bits())
            }
            t => {
                let k = [0i64, 1, -1, 2, 3, 7, 100, -128, 0x7fff_ffff][r.below(9) as usize];
                format!("iconst.{t} {k}")
            }
        };
        self.ins(rhs)
    }
}

const INT_OPS: &[&str] = &["iadd", "isub", "imul", "band", "bor", "bxor", "smin", "smax", "umin", "umax", "ishl", "ushr", "sshr", "rotl", "umulhi"];
const FLOAT_OPS: &[&str] = &["fadd", "fsub", "fmul", "fdiv", "fmin", "fmax", "fcopysign"];
const INT_CC: &[&str] = &["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"];
const FLOAT_CC: &[&str] = &["eq", "ne", "lt", "le", "gt", "ge", "ord", "uno"];

/// A random loop kernel `kern(p0, p1, p2: ptr, n: i64, inv: T) -> i64` and
/// its driver `drive(n, a, b, c) -> i64` (element offsets of the pointers in
/// one buffer).
pub(crate) fn gen_loop_kernel(seed: u64) -> String {
    let mut g = Gen { rng: Rng::new(seed), out: String::new(), next: 100 };
    let tys = [Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64];
    let ty = tys[g.rng.below(6) as usize];
    let esz = ty.bytes() as i64;
    let lg = esz.trailing_zeros();
    let int = ty.is_int();
    let ptr_iv = g.rng.chance(1, 4);
    let nred = if int { g.rng.below(3) } else { 0 };
    let float_red = !int && g.rng.chance(1, 5);
    let cc = ["ult", "slt", "ne"][g.rng.below(3) as usize];
    let mut src = String::from("decl @malloc(i64) -> i64 import\n\nfunc @kern(i64, i64, i64, i64, ");
    write!(src, "{ty}) -> i64 local {{\nblock0(v0: i64, v1: i64, v2: i64, v3: i64, v4: {ty}):\n").unwrap();
    // Reduction initial values.
    let mut red_init = Vec::new();
    for _ in 0..nred {
        red_init.push(g.konst(ty));
    }
    let finit = if float_red { Some(g.konst(ty)) } else { None };
    let zero = g.ins("iconst.i64 0".into());
    let lgv = g.ins(format!("iconst.i64 {lg}"));
    let end = if ptr_iv {
        let sh = g.ins(format!("ishl v3, {lgv}"));
        Some(g.ins(format!("iadd v0, {sh}")))
    } else {
        None
    };
    // Header params: iv (index or pointer), reductions, float reduction.
    let iv0 = if ptr_iv { "v0".to_string() } else { zero.clone() };
    let mut hargs = vec![iv0];
    hargs.extend(red_init.iter().cloned());
    if let Some(fi) = &finit {
        hargs.push(fi.clone());
    }
    g.line(format!("jump block1({})", hargs.join(", ")));
    src.push_str(&g.out);
    g.out.clear();
    // Header.
    let iv = g.v();
    let reds: Vec<String> = (0..nred).map(|_| g.v()).collect();
    let fred = finit.as_ref().map(|_| g.v());
    let mut ps = vec![format!("{iv}: i64")];
    ps.extend(reds.iter().map(|r| format!("{r}: {ty}")));
    if let Some(fr) = &fred {
        ps.push(format!("{fr}: {ty}"));
    }
    writeln!(src, "block1({}):", ps.join(", ")).unwrap();
    let mut exit_args = vec![iv.clone()];
    exit_args.extend(reds.iter().cloned());
    if let Some(fr) = &fred {
        exit_args.push(fr.clone());
    }
    let (cmp_l, cmp_r, ccx) = if ptr_iv { (iv.clone(), end.clone().unwrap(), "ne") } else { (iv.clone(), "v3".to_string(), cc) };
    let c = g.ins(format!("icmp {ccx} {cmp_l}, {cmp_r}"));
    if g.rng.chance(1, 2) {
        g.line(format!("brif {c}, block2, block3({})", exit_args.join(", ")));
    } else {
        let nc = g.ins(format!("bxor {c}, {}", "VONE"));
        g.line(format!("brif {nc}, block3({}), block2", exit_args.join(", ")));
    }
    src.push_str(&g.out.replace("VONE", "v99"));
    if src.contains("v99") {
        // Constant 1 for the inverted test, defined in the entry block.
        src = src.replacen("block0(v0: i64, v1: i64, v2: i64, v3: i64, ", "block0(v0: i64, v1: i64, v2: i64, v3: i64, ", 1);
        src = src.replacen("jump block1(", "v99 = iconst.i8 1\n  jump block1(", 1);
    }
    g.out.clear();
    // Body.
    src.push_str("block2:\n");
    let offv = if ptr_iv { None } else { Some(g.ins(format!("ishl {iv}, {lgv}"))) };
    let addr_of = |g: &mut Gen, p: &str| -> String {
        match &offv {
            Some(o) => g.ins(format!("iadd {p}, {o}")),
            None => {
                // Pointer IV: the other pointers advance with it.
                let d = g.ins(format!("isub {iv}, v0"));
                g.ins(format!("iadd {p}, {d}"))
            }
        }
    };
    let ptrs = ["v0", "v1", "v2"];
    let mut leaves: Vec<String> = vec!["v4".into()];
    let nloads = 1 + g.rng.below(3);
    for _ in 0..nloads {
        let p = ptrs[g.rng.below(3) as usize];
        let a = if p == "v0" && ptr_iv { iv.clone() } else { addr_of(&mut g, p) };
        let off = esz * g.rng.below(3) as i64;
        let fl = if g.rng.chance(1, 2) { "notrap " } else { "" };
        let x = g.ins(format!("load.{ty} {fl}{a}+{off}"));
        leaves.push(x);
    }
    if int && g.rng.chance(1, 4) {
        // Induction as data (non-i64 types truncate: refused).
        let d = if ty == Type::I64 { iv.clone() } else { g.ins(format!("trunc.{ty} {iv}")) };
        leaves.push(d);
    }
    let nexpr = 1 + g.rng.below(6);
    for _ in 0..nexpr {
        let pick = |g: &mut Gen, l: &Vec<String>| l[g.rng.below(l.len() as u64) as usize].clone();
        let a = pick(&mut g, &leaves);
        let b = if g.rng.chance(1, 5) { g.konst(ty) } else { pick(&mut g, &leaves) };
        let r = match g.rng.below(10) {
            0 | 1 => {
                // compare + select
                let cmp = if int {
                    format!("icmp {} {a}, {b}", INT_CC[g.rng.below(10) as usize])
                } else {
                    format!("fcmp {} {a}, {b}", FLOAT_CC[g.rng.below(8) as usize])
                };
                let c = g.ins(cmp);
                let x = pick(&mut g, &leaves);
                g.ins(format!("select {c}, {x}, {b}"))
            }
            2 => {
                let op = if int { ["ineg", "bnot", "popcnt", "clz"][g.rng.below(4) as usize] } else { ["fneg", "fabs", "sqrt", "floor", "nearest"][g.rng.below(5) as usize] };
                g.ins(format!("{op}.{ty} {a}"))
            }
            3 if int && ty.bits() >= 32 => {
                // Round trip through floats of the same width.
                let ft = if ty == Type::I32 { Type::F32 } else { Type::F64 };
                let conv = ["stof", "utof"][g.rng.below(2) as usize];
                let f = g.ins(format!("{conv}.{ft} {a}"));
                let back = ["ftos_sat", "ftou_sat"][g.rng.below(2) as usize];
                g.ins(format!("{back}.{ty} {f}"))
            }
            4 if g.rng.chance(1, 3) => {
                // Same-width bitcast to the other kind and back.
                if ty.bits() >= 32 {
                    let ot = match ty {
                        Type::I32 => Type::F32,
                        Type::F32 => Type::I32,
                        Type::I64 => Type::F64,
                        _ => Type::I64,
                    };
                    let x = g.ins(format!("bitcast.{ot} {a}"));
                    g.ins(format!("bitcast.{ty} {x}"))
                } else {
                    a.clone()
                }
            }
            _ => {
                let op = if int { INT_OPS[g.rng.below(INT_OPS.len() as u64) as usize] } else { FLOAT_OPS[g.rng.below(FLOAT_OPS.len() as u64) as usize] };
                g.ins(format!("{op} {a}, {b}"))
            }
        };
        leaves.push(r);
    }
    // Stores.
    let nstores = if nred == 0 && !float_red { 1 + g.rng.below(2) } else { g.rng.below(2) };
    for _ in 0..nstores {
        let p = ptrs[g.rng.below(3) as usize];
        let a = if p == "v0" && ptr_iv { iv.clone() } else { addr_of(&mut g, p) };
        let off = esz * g.rng.below(2) as i64;
        let x = leaves[leaves.len() - 1 - g.rng.below(leaves.len().min(3) as u64) as usize].clone();
        g.line(format!("store {x}, {a}+{off}"));
    }
    // Latch.
    let mut largs = Vec::new();
    let step = if ptr_iv { esz } else { 1 };
    let stepv = g.ins(format!("iconst.i64 {step}"));
    largs.push(g.ins(format!("iadd {iv}, {stepv}")));
    for r in &reds {
        let x = leaves[1 + g.rng.below(leaves.len() as u64 - 1) as usize].clone();
        let op = ["iadd", "smin", "smax", "umin", "umax", "isub", "bxor"][g.rng.below(7) as usize];
        let u = if op == "isub" || g.rng.chance(1, 2) { g.ins(format!("{op} {r}, {x}")) } else { g.ins(format!("{op} {x}, {r}")) };
        largs.push(u);
    }
    if let Some(fr) = &fred {
        let x = leaves[leaves.len() - 1].clone();
        largs.push(g.ins(format!("fadd {fr}, {x}")));
    }
    g.line(format!("jump block1({})", largs.join(", ")));
    src.push_str(&g.out);
    g.out.clear();
    // Exit: fold everything into an i64.
    let xs: Vec<String> = exit_args.iter().map(|_| g.v()).collect();
    let mut ps = vec![format!("{}: i64", xs[0])];
    for x in &xs[1..] {
        ps.push(format!("{x}: {ty}"));
    }
    writeln!(src, "block3({}):", ps.join(", ")).unwrap();
    let mut acc = xs[0].clone();
    for x in &xs[1..] {
        let w = match ty {
            Type::I64 => x.clone(),
            Type::F64 => g.ins(format!("bitcast.i64 {x}")),
            Type::F32 => {
                let b = g.ins(format!("bitcast.i32 {x}"));
                g.ins(format!("uext.i64 {b}"))
            }
            _ => g.ins(format!("sext.i64 {x}")),
        };
        acc = g.ins(format!("bxor {acc}, {w}"));
    }
    g.line(format!("return {acc}"));
    src.push_str(&g.out);
    src.push_str("}\n");
    // Driver.
    let inv = match ty {
        Type::F32 => format!("fconst.f32 {:#x}", 1.5f32.to_bits()),
        Type::F64 => format!("fconst.f64 {:#x}", 1.5f64.to_bits()),
        t => format!("iconst.{t} 77"),
    };
    write!(
        src,
        r#"
func @drive(i64, i64, i64, i64) -> i64 export {{
block0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 8192
  v5 = call @malloc(v4)
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 {lg}
  v9 = iconst.i64 1024
  v10 = iconst.i64 -7046029254386353131
  v11 = iconst.i64 29
  jump block1(v6)
block1(v20: i64):
  v21 = icmp ult v20, v9
  brif v21, block2, block3
block2:
  v22 = iconst.i64 3
  v23 = ishl v20, v22
  v24 = iadd v5, v23
  v25 = iadd v20, v7
  v26 = imul v25, v10
  v27 = ushr v26, v11
  v28 = bxor v26, v27
  v29 = iconst.i64 {mask}
  v30 = band v28, v29
  store v30, v24
  jump block1(v25)
block3:
  v40 = ishl v1, v8
  v41 = iadd v5, v40
  v42 = ishl v2, v8
  v43 = iadd v5, v42
  v44 = ishl v3, v8
  v45 = iadd v5, v44
  v46 = {inv}
  v47 = call @kern(v41, v43, v45, v0, v46)
  return v47
}}
"#,
        // Floats: keep values finite most of the time (clear high exponent bits).
        mask = match ty {
            Type::F64 => 0x3fff_ffff_ffff_ffffu64 as i64,
            Type::F32 => 0x3fff_ffff_3fff_ffffu64 as i64,
            _ => -1,
        }
    )
    .unwrap();
    src
}

/// Trip counts and pointer offsets (elements).
pub(crate) fn kernel_cases(seed: u64) -> Vec<Vec<Val>> {
    let mut r = Rng::new(seed ^ 0xabcdef);
    let mut v = Vec::new();
    for n in [0i64, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17, 33, 64, 100] {
        let base = 4 + r.below(40) as i64;
        let pick = |r: &mut Rng| -> i64 {
            match r.below(4) {
                0 => base,
                1 => base + r.below(4) as i64,
                2 => (base - r.below(4) as i64).max(0),
                _ => r.below(200) as i64,
            }
        };
        for _ in 0..3 {
            let (a, b, c) = (pick(&mut r), pick(&mut r), pick(&mut r));
            v.push(vec![Val::i64(n), Val::i64(a), Val::i64(b), Val::i64(c)]);
        }
    }
    v
}

fn check_program(seed: u64, src: &str, passes: &[&str], cases: &[Vec<Val>]) -> bool {
    let orig = parse_module(src).unwrap_or_else(|e| panic!("seed {seed}: parse: {e}\n{src}"));
    verify_module(&orig).unwrap_or_else(|e| panic!("seed {seed}: input does not verify: {e}\n{src}"));
    let mut m = orig.clone();
    let decls = m.decls.clone();
    let cx = PassCtx { decls: &decls, level: OptLevel::O2 };
    let mut changed = false;
    for b in m.bodies.iter_mut().flatten() {
        for p in passes {
            changed |= run_pass(p, b, &cx);
            if let Err(e) = forge_ir::verify::verify_function(b, Some(&decls)) {
                panic!("seed {seed}: {p} produced invalid IR: {e}\n{b}\n--- source:\n{src}");
            }
        }
    }
    let id = orig.decls.func_by_name("drive").unwrap();
    for args in cases {
        let a = run_outcome(&orig, id, args, 4_000_000);
        let b = run_outcome(&m, id, args, 16_000_000);
        if let Err(e) = check_refines(&a, &b) {
            panic!("seed {seed}: drive({args:?}): {e}\n--- source:\n{src}\n--- after {passes:?}:\n{m}");
        }
    }
    changed
}

pub(crate) fn fuzz_loop_kernels(seeds: std::ops::Range<u64>) -> (usize, usize) {
    let mut vectorized = 0;
    let n = seeds.end - seeds.start;
    for seed in seeds {
        let src = gen_loop_kernel(seed);
        let cases = kernel_cases(seed);
        let m = parse_module(&src).unwrap_or_else(|e| panic!("seed {seed}: parse: {e}\n{src}"));
        let mut t = m.clone();
        let decls = t.decls.clone();
        let cx = PassCtx { decls: &decls, level: OptLevel::O2 };
        let kid = m.decls.func_by_name("kern").unwrap();
        if let Some(b) = t.bodies[kid.index()].as_mut() {
            if run_pass("loop_vectorize", b, &cx) {
                vectorized += 1;
            }
        }
        check_program(seed, &src, &["loop_vectorize"], &cases);
        if seed % 4 == 0 {
            check_program(seed, &src, &["loop_vectorize", "instcombine", "cse", "licm", "dce", "cfg_simplify"], &cases);
        }
    }
    (vectorized, n as usize)
}

#[test]
fn fuzz_vector_loop_kernels() {
    let (v, n) = fuzz_loop_kernels(0..400);
    // The generator must actually exercise the vectorizer.
    assert!(v * 5 > n, "only {v} of {n} kernels vectorized");
}

#[test]
#[ignore]
fn fuzz_vector_long() {
    let n: u64 = std::env::var("FORGE_FUZZ_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(5000);
    let start: u64 = std::env::var("FORGE_FUZZ_START").ok().and_then(|s| s.parse().ok()).unwrap_or(100_000);
    let (v, n) = fuzz_loop_kernels(start..start + n);
    eprintln!("vectorized {v} of {n} loop kernels");
}
