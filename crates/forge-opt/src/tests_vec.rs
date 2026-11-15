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
        let a = if p == "v0" && ptr_iv {
            iv.clone()
        } else if !ptr_iv && g.rng.chance(1, 4) {
            // Walking down: p[n - 1 - i].
            let m = g.ins(format!("isub v3, {iv}"));
            let one = g.ins("iconst.i64 -1".into());
            let r = g.ins(format!("iadd {m}, {one}"));
            let o = g.ins(format!("ishl {r}, {lgv}"));
            g.ins(format!("iadd {p}, {o}"))
        } else {
            addr_of(&mut g, p)
        };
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
    let cx = PassCtx { decls: &decls, level: OptLevel::O2, attrs: None };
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
        let cx = PassCtx { decls: &decls, level: OptLevel::O2, attrs: None };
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

// ------------------------------------------------------------------- SLP

/// Random expression tree for one lane; `lane` selects per-lane leaves
/// (`a[lane]`), `div` makes this lane's shape differ (not isomorphic).
fn slp_expr(g: &mut Gen, ty: Type, shape_seed: u64, lane: usize, depth: u32, div: bool, out: &mut Vec<String>) -> String {
    let mut r = Rng::new(shape_seed);
    let int = ty.is_int();
    let esz = ty.bytes() as usize;
    let kind = if depth == 0 { 4 + r.below(3) } else { r.below(7) };
    let kind = if div && depth == 0 { (kind + 1) % 7 } else { kind };
    fn ins(g: &mut Gen, out: &mut Vec<String>, rhs: String) -> String {
        let v = g.v();
        out.push(format!("{v} = {rhs}"));
        v
    }
    match kind {
        0..=2 => {
            let ops = if int { &["iadd", "isub", "imul", "band", "bor", "bxor", "smin", "umax", "ishl"][..] } else { FLOAT_OPS };
            let op = ops[r.below(ops.len() as u64) as usize];
            let a = slp_expr(g, ty, r.next_u64(), lane, depth.saturating_sub(1), div && r.chance(1, 2), out);
            let b = slp_expr(g, ty, r.next_u64(), lane, depth.saturating_sub(1), div && r.chance(1, 2), out);
            ins(g, out, format!("{op} {a}, {b}"))
        }
        3 => {
            let op = if int { ["ineg", "bnot"][r.below(2) as usize] } else { ["fneg", "fabs", "sqrt"][r.below(3) as usize] };
            let a = slp_expr(g, ty, r.next_u64(), lane, depth.saturating_sub(1), div, out);
            ins(g, out, format!("{op}.{ty} {a}"))
        }
        4 | 5 => {
            // Load lane `lane` of one of the inputs (sometimes a shifted lane).
            let p = ["v1", "v2"][r.below(2) as usize];
            let shift = if r.chance(1, 6) { 1 } else { 0 };
            ins(g, out, format!("load.{ty} {p}+{}", (lane + shift) * esz))
        }
        _ => {
            if r.chance(1, 2) {
                "v3".to_string()
            } else {
                ins(g, out, if int { format!("iconst.{ty} {}", 3 + lane as i64 * r.below(2) as i64) } else { format!("fconst.{ty} {:#x}", if ty == Type::F64 { (1.5f64 + lane as f64 * r.below(2) as f64).to_bits() } else { (1.5f32 + lane as f32).to_bits() as u64 }) })
            }
        }
    }
}

/// Straight-line kernel `kern(p, a, b, x) -> T`: `p[l] = expr_l(a, b, x)`
/// for every lane, statements of the lanes interleaved at random, an extra
/// store through `b` sometimes, and a scalar result using some lanes.
pub(crate) fn gen_slp_block(seed: u64) -> String {
    let mut g = Gen { rng: Rng::new(seed), out: String::new(), next: 10 };
    let ty = [Type::F64, Type::I64, Type::F32, Type::I32][g.rng.below(4) as usize];
    let lanes = (16 / ty.bytes()) as usize;
    let esz = ty.bytes() as usize;
    let shape = g.rng.next_u64();
    let depth = 1 + g.rng.below(3) as u32;
    let mut per_lane: Vec<Vec<String>> = Vec::new();
    let mut results = Vec::new();
    for l in 0..lanes {
        let div = g.rng.chance(1, 8);
        let mut out = Vec::new();
        let r = slp_expr(&mut g, ty, shape, l, depth, div, &mut out);
        let r = if r == "v3" {
            let v = g.v();
            out.push(format!("{v} = {} v3, v3", if ty.is_int() { "iadd" } else { "fadd" }));
            v
        } else {
            r
        };
        out.push(format!("store {r}, v0+{}", l * esz));
        results.push(r);
        per_lane.push(out);
    }
    // Interleave the lanes' statements (each lane keeps its order).
    let mut body = Vec::new();
    let mut idx = vec![0usize; lanes];
    let grouped = g.rng.chance(1, 2);
    loop {
        let live: Vec<usize> = (0..lanes).filter(|&l| idx[l] < per_lane[l].len()).collect();
        if live.is_empty() {
            break;
        }
        let l = if grouped { live[0] } else { live[g.rng.below(live.len() as u64) as usize] };
        body.push(per_lane[l][idx[l]].clone());
        idx[l] += 1;
        if g.rng.chance(1, 40) {
            body.push(format!("store v3, v2+{}", esz * g.rng.below(4) as usize));
        }
    }
    let mut ret = results[0].clone();
    if g.rng.chance(1, 2) {
        let v = g.v();
        body.push(format!("{v} = {} {ret}, {}", if ty.is_int() { "bxor" } else { "fsub" }, results[lanes - 1]));
        ret = v;
    }
    slp_program(ty, &body, &ret)
}

/// `kern(p, a, b, x) -> T` with the given body and its driver (128 words
/// of pseudo-random lanes behind `p`, `a` and `b`).
fn slp_program(ty: Type, body: &[String], ret: &str) -> String {
    let esz = ty.bytes() as usize;
    let mut src = format!("decl @malloc(i64) -> i64 import\n\nfunc @kern(i64, i64, i64, {ty}) -> {ty} local {{\nblock0(v0: i64, v1: i64, v2: i64, v3: {ty}):\n");
    for s in body {
        writeln!(src, "  {s}").unwrap();
    }
    writeln!(src, "  return {ret}\n}}").unwrap();
    let (inv, rt) = match ty {
        Type::F32 => (format!("fconst.f32 {:#x}", 0.75f32.to_bits()), "f32"),
        Type::F64 => (format!("fconst.f64 {:#x}", 0.75f64.to_bits()), "f64"),
        Type::I32 => ("iconst.i32 1234567".to_string(), "i32"),
        _ => ("iconst.i64 -98765432123".to_string(), "i64"),
    };
    write!(
        src,
        r#"
func @drive(i64, i64, i64, i64) -> {rt} export {{
block0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 1024
  v5 = call @malloc(v4)
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v9 = iconst.i64 128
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
  v40 = iconst.i64 {lg}
  v41 = ishl v1, v40
  v42 = iadd v5, v41
  v43 = ishl v2, v40
  v44 = iadd v5, v43
  v45 = ishl v3, v40
  v46 = iadd v5, v45
  v47 = {inv}
  v48 = call @kern(v42, v44, v46, v47)
  return v48
}}
"#,
        lg = esz.trailing_zeros(),
        mask = match ty {
            Type::F64 => 0x3fff_ffff_ffff_ffffu64 as i64,
            Type::F32 => 0x3fff_ffff_3fff_ffffu64 as i64,
            _ => -1,
        }
    )
    .unwrap();
    src
}

fn slp_cases(seed: u64) -> Vec<Vec<Val>> {
    let mut r = Rng::new(seed ^ 0x5151);
    let mut v = Vec::new();
    for _ in 0..24 {
        let base = 8 + r.below(16) as i64;
        let mut pick = || if r.chance(1, 2) { base + r.below(6) as i64 - 3 } else { r.below(100) as i64 };
        v.push(vec![Val::i64(0), Val::i64(pick()), Val::i64(pick()), Val::i64(pick())]);
    }
    v
}

/// Loop with loop-carried lanes `s_l' = expr_l(s, x)` and a horizontal
/// combination used after the loop.
pub(crate) fn gen_slp_loop(seed: u64) -> String {
    let mut g = Gen { rng: Rng::new(seed), out: String::new(), next: 30 };
    let ty = [Type::F64, Type::I64, Type::F32, Type::I32][g.rng.below(4) as usize];
    let lanes = (16 / ty.bytes()) as usize;
    let int = ty.is_int();
    let as_bits = !int && g.rng.chance(1, 2);
    let pty = if as_bits { ty.as_int() } else { ty };
    let shape = g.rng.next_u64();
    // Params: i, then the lanes, then an extra scalar accumulator.
    let ps: Vec<String> = (0..lanes).map(|_| g.v()).collect();
    let acc = g.v();
    let iv = g.v();
    let mut body = Vec::new();
    let mut vals = Vec::new();
    // Lane values as `ty`.
    for (l, p) in ps.iter().enumerate() {
        if as_bits {
            let v = g.v();
            body.push(format!("{v} = bitcast.{ty} {p}"));
            vals.push(v);
        } else {
            vals.push(p.clone());
        }
        let _ = l;
    }
    let mut next = Vec::new();
    let div_lane = if g.rng.chance(1, 6) { Some(g.rng.below(lanes as u64) as usize) } else { None };
    for l in 0..lanes {
        let mut r = Rng::new(shape);
        let op1 = if int { ["iadd", "isub", "bxor", "imul", "smax"][r.below(5) as usize] } else { ["fadd", "fsub", "fmul", "fmin"][r.below(4) as usize] };
        let op2 = if int { ["iadd", "bor", "umin"][r.below(3) as usize] } else { ["fadd", "fmul", "fsub"][r.below(3) as usize] };
        let k = g.v();
        body.push(if int { format!("{k} = iconst.{ty} {}", 3 + l) } else { format!("{k} = fconst.{ty} {:#x}", if ty == Type::F64 { (0.5f64 + l as f64 * 0.25).to_bits() } else { (0.5f32 + l as f32 * 0.25).to_bits() as u64 }) });
        let other = if r.chance(1, 3) { vals[(l + 1) % lanes].clone() } else { "v1".into() };
        let t = g.v();
        let op1 = if Some(l) == div_lane { op2 } else { op1 };
        body.push(format!("{t} = {op1} {}, {other}", vals[l]));
        let u = g.v();
        body.push(format!("{u} = {op2} {t}, {k}"));
        let nb = if as_bits {
            let b = g.v();
            body.push(format!("{b} = bitcast.{pty} {u}"));
            b
        } else {
            u.clone()
        };
        next.push((u, nb));
    }
    // Horizontal op of the first two new lanes into the accumulator.
    let h = g.v();
    let hop = if int { "iadd" } else { "fadd" };
    body.push(format!("{h} = {hop} {}, {}", next[0].0, next[1].0));
    let acc2 = g.v();
    body.push(format!("{acc2} = {hop} {acc}, {h}"));
    let one = g.v();
    let iv2 = g.v();
    body.push(format!("{one} = iconst.i64 1"));
    body.push(format!("{iv2} = iadd {iv}, {one}"));
    let mut src = format!("func @kern(i64, {ty}) -> {ty} export {{\nblock0(v0: i64, v1: {ty}):\n");
    let mut init = Vec::new();
    for l in 0..lanes {
        let c = format!("v{}", 2 + l);
        writeln!(src, "  {c} = {}", if pty.is_int() { format!("iconst.{pty} {}", 7 * l as i64 - 5) } else { format!("fconst.{pty} {:#x}", if pty == Type::F64 { (1.0f64 - l as f64).to_bits() } else { (1.0f32 - l as f32).to_bits() as u64 }) }).unwrap();
        init.push(c);
    }
    writeln!(src, "  v20 = {}", if int { format!("iconst.{ty} 0") } else { format!("fconst.{ty} 0x0") }).unwrap();
    writeln!(src, "  v21 = iconst.i64 0").unwrap();
    writeln!(src, "  jump block1({}, v20, v21)", init.join(", ")).unwrap();
    let mut params: Vec<String> = ps.iter().map(|p| format!("{p}: {pty}")).collect();
    params.push(format!("{acc}: {ty}"));
    params.push(format!("{iv}: i64"));
    writeln!(src, "block1({}):", params.join(", ")).unwrap();
    writeln!(src, "  v22 = icmp ult {iv}, v0\n  brif v22, block2, block3").unwrap();
    writeln!(src, "block2:").unwrap();
    for s in &body {
        writeln!(src, "  {s}").unwrap();
    }
    let mut largs: Vec<String> = next.iter().map(|x| x.1.clone()).collect();
    largs.push(acc2);
    largs.push(iv2);
    writeln!(src, "  jump block1({})", largs.join(", ")).unwrap();
    writeln!(src, "block3:").unwrap();
    // Use every lane after the loop.
    let mut r = acc.clone();
    for p in &ps {
        let x = if as_bits {
            let v = g.v();
            writeln!(src, "  {v} = bitcast.{ty} {p}").unwrap();
            v
        } else {
            p.clone()
        };
        let v = g.v();
        writeln!(src, "  {v} = {} {r}, {x}", if int { "bxor" } else { "fsub" }).unwrap();
        r = v;
    }
    writeln!(src, "  return {r}\n}}").unwrap();
    src
}

pub(crate) fn fuzz_slp(seeds: std::ops::Range<u64>) -> (usize, usize) {
    let mut packed = 0;
    let n = (seeds.end - seeds.start) as usize;
    for seed in seeds {
        let src = gen_slp_block(seed);
        if check_program(seed, &src, &["slp", "dce"], &slp_cases(seed)) {
            packed += 1;
        }
        let src = gen_slp_loop(seed);
        let m = parse_module(&src).unwrap_or_else(|e| panic!("seed {seed}: parse: {e}\n{src}"));
        verify_module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
        let mut t = m.clone();
        let decls = t.decls.clone();
        let cx = PassCtx { decls: &decls, level: OptLevel::O2, attrs: None };
        let changed = t.bodies.iter_mut().flatten().fold(false, |c, b| {
            let r = run_pass("slp", b, &cx);
            run_pass("dce", b, &cx);
            forge_ir::verify::verify_function(b, Some(&decls)).unwrap_or_else(|e| panic!("seed {seed}: slp loop: {e}\n{b}\n--- source:\n{src}"));
            c | r
        });
        if changed {
            packed += 1;
        }
        let id = m.decls.func_by_name("kern").unwrap();
        let ty = m.decls.func(id).sig.params[1].ty;
        for nn in [0i64, 1, 2, 5, 33] {
            for x in [0.5f64, -3.0, f64::NAN, 1e200] {
                let xv = match ty {
                    Type::F64 => Val::f64(x),
                    Type::F32 => Val::f32(x as f32),
                    t => Val::new(t, x as i64 as u128),
                };
                let args = vec![Val::i64(nn), xv];
                let a = run_outcome(&m, id, &args, 1_000_000);
                let b = run_outcome(&t, id, &args, 4_000_000);
                if let Err(e) = check_refines(&a, &b) {
                    panic!("seed {seed}: kern({args:?}): {e}\n--- source:\n{src}\n--- after slp:\n{t}");
                }
            }
        }
    }
    (packed, 2 * n)
}

#[test]
fn fuzz_slp_kernels() {
    let (p, n) = fuzz_slp(0..300);
    assert!(p * 6 > n, "only {p} of {n} SLP programs packed");
}

/// Straight-line f64 kernel with several division / square-root chains
/// (isomorphic most of the time), each result used by scalar code before
/// the next chain starts; some chains read a horizontal sum, some depend
/// on the previous result.
pub(crate) fn gen_slp_pairs(seed: u64) -> String {
    let mut g = Gen { rng: Rng::new(seed ^ 0x7a1e), out: String::new(), next: 10 };
    let ty = Type::F64;
    let shape = g.rng.next_u64();
    let depth = 1 + g.rng.below(3) as u32;
    let n = 2 + g.rng.below(5) as usize;
    let root = g.rng.below(4);
    let hsum = g.rng.chance(1, 2);
    let mut body: Vec<String> = Vec::new();
    let mut acc = "v3".to_string();
    let mut prev: Option<String> = None;
    for k in 0..n {
        let mut out = Vec::new();
        let odd = g.rng.chance(1, 10);
        let mut e = slp_expr(&mut g, ty, shape, k, depth, odd, &mut out);
        if hsum {
            let (v, q, h, s) = (g.v(), g.v(), g.v(), g.v());
            out.push(format!("{v} = load.v128 v1+{}", 8 * k));
            out.push(format!("{q} = vfmul.f64x2 {v}, {v}"));
            out.push(format!("{h} = vreduce_fadd.f64x2 {q}"));
            out.push(format!("{s} = fadd {h}, {e}"));
            e = s;
        }
        if let Some(p) = prev.as_ref().filter(|_| g.rng.chance(1, 12)) {
            let s = g.v();
            out.push(format!("{s} = fmul {e}, {p}"));
            e = s;
        }
        let r = g.v();
        let c = g.v();
        match root {
            0 => {
                out.push(format!("{c} = fconst.f64 {:#x}", 0.01f64.to_bits()));
                out.push(format!("{r} = fdiv {c}, {e}"));
            }
            1 => out.push(format!("{r} = fdiv {e}, v3")),
            2 => out.push(format!("{r} = sqrt.f64 {e}")),
            _ => {
                let q = g.v();
                out.push(format!("{q} = sqrt.f64 {e}"));
                out.push(format!("{c} = fmul {e}, {q}"));
                out.push(format!("{r} = fdiv v3, {c}"));
            }
        }
        // Scalar users of the result (and sometimes of the operand).
        let a = g.v();
        out.push(format!("{a} = fadd {acc}, {r}"));
        acc = a;
        if g.rng.chance(1, 3) {
            out.push(format!("store {r}, v0+{}", 8 * k));
        }
        if g.rng.chance(1, 4) {
            let a = g.v();
            out.push(format!("{a} = fmul {acc}, {e}"));
            acc = a;
        }
        if g.rng.chance(1, 10) {
            out.push(format!("store v3, v2+{}", 8 * g.rng.below(4)));
        }
        prev = Some(r);
        body.extend(out);
    }
    slp_program(ty, &body, &acc)
}

pub(crate) fn fuzz_slp_pairs(seeds: std::ops::Range<u64>) -> (usize, usize) {
    let mut packed = 0;
    let n = (seeds.end - seeds.start) as usize;
    for seed in seeds {
        let src = gen_slp_pairs(seed);
        if check_program(seed, &src, &["slp_pairs", "dce"], &slp_cases(seed)) {
            packed += 1;
        }
        check_program(seed, &src, &["slp", "dce", "slp_pairs", "dce"], &slp_cases(seed));
    }
    (packed, n)
}

#[test]
fn fuzz_slp_pair_kernels() {
    let (p, n) = fuzz_slp_pairs(0..400);
    assert!(p * 5 > n, "only {p} of {n} division-pair programs packed");
}

#[test]
#[ignore]
fn fuzz_slp_long() {
    let n: u64 = std::env::var("FORGE_FUZZ_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(5000);
    let start: u64 = std::env::var("FORGE_FUZZ_START").ok().and_then(|s| s.parse().ok()).unwrap_or(100_000);
    let (p, n) = fuzz_slp(start..start + n);
    eprintln!("packed {p} of {n} SLP programs");
    let (p, n) = fuzz_slp_pairs(start..start + n as u64);
    eprintln!("packed {p} of {n} division-pair programs");
}
