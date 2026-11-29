//! Sinks a computation into the only branch target that uses it.
//!
//! ```text
//! loop: rest_len = isub n, i              loop: b = load.i8 p+i
//!       b = load.i8 p+i                         brif b, esc, loop
//!       brif b, esc, loop            =>   esc:  rest_len = isub n, i
//! esc:  ... rest_len ...                        ... rest_len ...
//! ```
//! `bytes.split_at(i)` / `split_first()` in a scanning loop compute the
//! remainder of the slice on every iteration, for the exit that handles a
//! special byte. A pure instruction all of whose uses are dominated by one
//! successor of its block, a successor that has no other predecessor, is
//! computed there instead: the other paths out of the block no longer pay
//! for it (nor keep its result in a register or a stack slot).
//!
//! A cycle through the target must pass through its sole predecessor too,
//! so sinking cannot move the computation into a deeper loop. Nonvolatile
//! `readonly notrap` loads can also sink through an ordinary branch when
//! the rest of the source block has no memory or control effects.

use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;

fn sinkable(d: &InstData, loads_ok: bool) -> bool {
    if let InstData::Load { flags, .. } = *d {
        return loads_ok && flags.contains(MemFlags::READONLY);
    }
    // Constants and addresses are placed by `fsched` and the backend.
    d.is_pure()
        && !matches!(
            d,
            InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Vconst { .. }
                | InstData::StackAddr { .. }
                | InstData::SymbolAddr { .. }
        )
}

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    let ana = crate::util::analyses(f);
    let cfg = &ana.cfg;
    let target_of = |b: Block, t: Block| t != b && cfg.preds(t).len() == 1;
    let has_target = |b: Block| {
        let s = cfg.succs(b);
        s.len() >= 2 && s.iter().any(|&t| target_of(b, t))
    };
    if !f.layout.iter().any(|&b| has_target(b)) {
        return false;
    }
    let ana = crate::util::analyses_dom(f);
    let dt = ana.dt();
    let mut inst_block = vec![Block::INVALID; f.insts.len()];
    let mut users: Vec<SmallVec<[Inst; 2]>> = vec![SmallVec::new(); f.values.len()];
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            inst_block[i.index()] = b;
            f.for_each_arg(i, |v| users[f.resolve(v).index()].push(i));
        }
    }
    let mut changed = false;
    let mut moved: Vec<(Inst, Block)> = Vec::new();
    // Reverse post-order: a computation keeps sinking through a chain of
    // branches. Within a block, users sink before their operands.
    for bi in 0..dt.rpo.len() {
        let b = dt.rpo[bi];
        if !has_target(b) {
            continue;
        }
        let targets: SmallVec<[Block; 2]> = cfg.succs(b).iter().copied().filter(|&t| target_of(b, t)).collect();
        moved.clear();
        let n = f.block_insts(b).len();
        // A call (including the call of an invoke), store, atomic access,
        // fence or volatile load can change what a later read observes.
        let mut loads_ok = f.terminator(b).is_some_and(|t| matches!(f.inst(t), InstData::Brif { .. } | InstData::Switch { .. }));
        for k in (0..n.saturating_sub(1)).rev() {
            let i = f.block_insts(b)[k];
            let d = f.inst(i);
            loads_ok &= d.is_pure()
                || matches!(d, InstData::Load { flags, .. } if flags.contains(MemFlags::NOTRAP) && !flags.contains(MemFlags::VOLATILE));
            if !sinkable(d, loads_ok) {
                continue;
            }
            let mut target: Option<Block> = None;
            let mut ok = true;
            'uses: for r in f.inst_results(i) {
                for &u in &users[r.index()] {
                    let ub = inst_block[u.index()];
                    if ub == b || !ub.is_valid() || !dt.is_reachable(ub) {
                        ok = false;
                        break 'uses;
                    }
                    match target {
                        Some(t) if dt.dominates(t, ub) => {}
                        Some(_) => {
                            ok = false;
                            break 'uses;
                        }
                        None => match targets.iter().find(|&&t| dt.dominates(t, ub)) {
                            Some(&t) => target = Some(t),
                            None => {
                                ok = false;
                                break 'uses;
                            }
                        },
                    }
                }
            }
            // An unused instruction is left to dce.
            let Some(t) = target.filter(|_| ok) else { continue };
            inst_block[i.index()] = t;
            moved.push((i, t));
        }
        if moved.is_empty() {
            continue;
        }
        changed = true;
        f.blocks[b.index()].insts.retain(|i| inst_block[i.index()] == b);
        for &t in &targets {
            // `moved` is in reverse block order.
            let new: SmallVec<[Inst; 8]> = moved.iter().rev().filter(|m| m.1 == t).map(|m| m.0).collect();
            if !new.is_empty() {
                // Capture the exception register before any sunk code.
                let at = usize::from(f.block_insts(t).first().is_some_and(|&i| matches!(f.inst(i), InstData::LandingPad)));
                f.blocks[t.index()].insts.splice(at..at, new);
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use forge_interp::{Interpreter, Val};
    use forge_ir::{parse::parse_module, verify::verify_module};

    fn apply(src: &str) -> (Module, Module, bool) {
        let orig = parse_module(src).unwrap();
        verify_module(&orig).unwrap();
        let mut m = orig.clone();
        let id = m.decls.func_by_name("f").unwrap();
        let cx = PassCtx { decls: &m.decls, level: crate::OptLevel::O2, attrs: None };
        let changed = crate::run_pass("sink", m.bodies[id.index()].as_mut().unwrap(), &cx);
        verify_module(&m).unwrap();
        (orig, m, changed)
    }

    #[test]
    fn sinks_a_readonly_load_and_its_user_to_the_cold_arm() {
        let (orig, m, changed) = apply(r#"
data @byte local rodata align 1 = "\0d"
func @f(i8, i64) -> i64 export {
block0(v0: i8, v1: i64):
  v2 = load.i8 readonly notrap v1
  v3 = uext.i64 v2
  brif v0, block1, block2
block1: cold
  return v3
block2:
  v4 = iconst.i64 0
  return v4
}
"#);
        assert!(changed);
        let id = m.decls.func_by_name("f").unwrap();
        let f = m.body(id).unwrap();
        assert_eq!(f.block_insts(f.entry_block().unwrap()).len(), 1);
        let cold = f.block_insts(f.layout[1]);
        assert!(matches!(f.inst(cold[0]), InstData::Load { .. }));
        assert!(matches!(f.inst(cold[1]), InstData::Unary { op: UnaryOp::Uext, .. }));
        let byte = orig.decls.data_by_name("byte").unwrap();
        for (selector, expected, saved) in [(0, 0, 2), (1, 13, 0)] {
            let mut before = Interpreter::new(&orig);
            let mut after = Interpreter::new(&m);
            let args = [Val::i8(selector), Val::u64(before.symbol_addr(Symbol::Data(byte)))];
            let result = before.call(id, &args).unwrap();
            assert_eq!(result, [Val::u64(expected)]);
            assert_eq!(after.call(id, &args).unwrap(), result);
            assert_eq!(before.steps - after.steps, saved);
        }
    }

    #[test]
    fn keeps_loads_that_can_trap_or_would_cross_memory_effects() {
        for (flags, effect) in [
            ("readonly", ""),
            ("notrap", ""),
            ("readonly notrap volatile", ""),
            ("readonly notrap", "call @opaque(v2)"),
            ("readonly notrap", "store v0, v2"),
            ("readonly notrap", "v4 = atomic_load.i64 acquire v2"),
            ("readonly notrap", "v4 = load.i64 notrap volatile v2"),
        ] {
            let src = format!(r#"
decl @opaque(i64) import
func @f(i8, i64, i64) -> i8 export {{
block0(v0: i8, v1: i64, v2: i64):
  v3 = load.i8 {flags} v1
  {effect}
  brif v0, block1, block2
block1: cold
  return v3
block2:
  return v0
}}
"#);
            assert!(!apply(&src).2, "{flags} across {effect}");
        }
    }

    #[test]
    fn keeps_a_load_outside_a_loop_and_across_an_invoke() {
        assert!(!apply(r#"
func @f(i64, i64) -> i8 export {
block0(v0: i64, v1: i64):
  v2 = load.i8 readonly notrap v1
  brif v0, block1(v0), block2
block1(v3: i64):
  v4 = iconst.i64 1
  v5 = isub v3, v4
  brif v5, block1(v5), block3
block2:
  v6 = iconst.i8 0
  return v6
block3:
  return v2
}
"#).2);
        let (_, m, changed) = apply(r#"
unwind
decl @opaque(i64) import
func @f(i64, i64) -> i64 export {
block0(v0: i64, v1: i64):
  v2 = load.i64 readonly notrap v1
  v3 = imul v0, v0
  call @opaque(v0)
  invoke block1, catch block2
block1:
  return v2
block2: cold
  v4 = landingpad
  v5 = iadd v3, v4
  return v5
}
"#);
        assert!(changed);
        let f = m.body(m.decls.func_by_name("f").unwrap()).unwrap();
        assert!(matches!(f.inst(f.block_insts(f.layout[0])[0]), InstData::Load { .. }));
        let pad = f.block_insts(f.layout[2]);
        assert!(matches!(f.inst(pad[0]), InstData::LandingPad));
        assert!(matches!(f.inst(pad[1]), InstData::Binary { op: BinaryOp::Imul, .. }));
    }
}
