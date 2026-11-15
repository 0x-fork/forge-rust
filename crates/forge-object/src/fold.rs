//! Identical code folding, shared by the Mach-O and ELF writers.

use forge_codegen::{CompiledFunction, RelocTarget, UnwindInfo};
use forge_ir::{DataId, DataKind, FuncId, Linkage, ModuleDecls, Symbol as IrSymbol};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

/// Name prefix of the anonymous constant allocations made by the rustc
/// frontend (string literals, vtables, promoted constants). Their address
/// is not significant, so identical ones are merged, and their symbols are
/// not in the linked symbol table: linker-private (`l` prefix) on Mach-O,
/// where the linker still sees one atom per allocation (dead stripping);
/// the section symbol of their own section on ELF (LLVM's are `.L` names).
pub(crate) const ANON_DATA_PREFIX: &str = "__forge_alloc.";

/// Identical code folding. Returns, per entry of `funcs` and per data
/// declaration, the index of the entry it is emitted as (itself when it is
/// not folded; a representative always comes first).
///
/// Functions are folded when their machine code, relocations, unwind
/// encoding and LSDA are identical (rustc's functions are `unnamed_addr`:
/// LLVM's MergeFunctions does the same); anonymous read-only allocations
/// when their bytes, alignment and relocations are. Relocation targets are
/// compared after folding, to a fixed point: two vtables of identical
/// functions fold, then the functions that only differ by the vtable.
pub(crate) fn fold_identical(decls: &ModuleDecls, funcs: &[(FuncId, CompiledFunction)], enabled: bool) -> (Vec<u32>, Vec<u32>) {
    let mut fcanon: Vec<u32> = (0..funcs.len() as u32).collect();
    let mut dcanon: Vec<u32> = (0..decls.datas.len() as u32).collect();
    if !enabled || std::env::var_os("FORGE_NO_ICF").is_some() {
        return (fcanon, dcanon);
    }
    let mut slot = vec![u32::MAX; decls.funcs.len()];
    for (k, (id, _)) in funcs.iter().enumerate() {
        slot[id.index()] = k as u32;
    }
    // A weak definition may be replaced by another object's at link time.
    let f_ok: Vec<bool> =
        funcs.iter().map(|(id, cf)| decls.func(*id).linkage != Linkage::Weak && !cf.code.is_empty()).collect();
    let d_ok: Vec<bool> = decls
        .datas
        .iter()
        .map(|d| {
            d.linkage == Linkage::Local
                && d.kind == DataKind::ReadOnly
                && !d.bytes.is_empty()
                && d.name.starts_with(ANON_DATA_PREFIX)
        })
        .collect();
    for _ in 0..8 {
        let mut changed = false;
        {
            // Sized for every function: a table that grows hashes the code
            // of all its keys again, each time.
            let mut seen: FxHashMap<(&[u8], Vec<forge_codegen::Reloc>, UnwindInfo, &[u8], u32), u32> =
                FxHashMap::with_capacity_and_hasher(funcs.len(), Default::default());
            for (k, (_, cf)) in funcs.iter().enumerate() {
                if !f_ok[k] || fcanon[k] != k as u32 {
                    continue;
                }
                let relocs = cf
                    .relocs
                    .iter()
                    .map(|r| {
                        let mut r = *r;
                        r.target = match r.target {
                            RelocTarget::Func(f) if slot[f.index()] != u32::MAX => {
                                RelocTarget::Func(funcs[fcanon[slot[f.index()] as usize] as usize].0)
                            }
                            RelocTarget::Data(d) => RelocTarget::Data(DataId::new(dcanon[d.index()] as usize)),
                            t => t,
                        };
                        r
                    })
                    .collect();
                match seen.entry((&cf.code[..], relocs, cf.unwind, &cf.lsda[..], cf.align)) {
                    Entry::Occupied(e) => {
                        fcanon[k] = *e.get();
                        changed = true;
                    }
                    Entry::Vacant(e) => {
                        e.insert(k as u32);
                    }
                }
            }
        }
        {
            let mut seen: FxHashMap<(&[u8], Vec<forge_ir::DataReloc>, u32), u32> =
                FxHashMap::with_capacity_and_hasher(decls.datas.len(), Default::default());
            for (i, d) in decls.datas.iter().enumerate() {
                if !d_ok[i] || dcanon[i] != i as u32 {
                    continue;
                }
                let relocs = d
                    .relocs
                    .iter()
                    .map(|r| {
                        let mut r = *r;
                        r.target = match r.target {
                            IrSymbol::Func(f) if slot[f.index()] != u32::MAX => {
                                IrSymbol::Func(funcs[fcanon[slot[f.index()] as usize] as usize].0)
                            }
                            IrSymbol::Data(t) => IrSymbol::Data(DataId::new(dcanon[t.index()] as usize)),
                            t => t,
                        };
                        r
                    })
                    .collect();
                match seen.entry((&d.bytes[..], relocs, d.align)) {
                    Entry::Occupied(e) => {
                        dcanon[i] = *e.get();
                        changed = true;
                    }
                    Entry::Vacant(e) => {
                        e.insert(i as u32);
                    }
                }
            }
        }
        if !changed {
            break;
        }
        // A representative precedes what folds into it.
        for k in 0..fcanon.len() {
            fcanon[k] = fcanon[fcanon[k] as usize];
        }
        for i in 0..dcanon.len() {
            dcanon[i] = dcanon[dcanon[i] as usize];
        }
    }
    (fcanon, dcanon)
}

/// Whether `d` is an anonymous constant allocation (see [`ANON_DATA_PREFIX`]).
fn is_anon_const(d: &forge_ir::DataDecl) -> bool {
    d.linkage == Linkage::Local && d.kind == DataKind::ReadOnly && !d.bytes.is_empty() && d.name.starts_with(ANON_DATA_PREFIX)
}

/// Content keys of the anonymous constant allocations: two allocations
/// with the same key have the same contents in every object file of a
/// link, so the linker may keep one of them (a crate's copies of the
/// source paths, panic messages and `Location`s of the generic code it
/// instantiates are the same as the other crates').
///
/// The key hashes the alignment, the bytes and the relocations; a
/// relocation target is named by its key when it is an anonymous constant
/// and by its symbol name otherwise. An allocation that refers to a local
/// symbol has no key (the name means something else in another object),
/// nor does one on a reference cycle.
pub(crate) fn content_keys(decls: &ModuleDecls, dcanon: &[u32]) -> Vec<Option<u128>> {
    use std::hash::Hasher;
    #[derive(Clone, Copy)]
    enum State {
        New,
        Busy,
        Done(Option<u128>),
    }
    fn key(decls: &ModuleDecls, dcanon: &[u32], state: &mut [State], i: usize, depth: u32) -> Option<u128> {
        match state[i] {
            State::Done(k) => return k,
            State::Busy => return None,
            State::New => {}
        }
        state[i] = State::Busy;
        let k = (|| {
            let d = &decls.datas[i];
            if !is_anon_const(d) || depth > 100 {
                return None;
            }
            // Everything but the bytes, as fixed-size fields and
            // length-prefixed names: hashed in one call (a hasher call
            // costs more than hashing a few bytes).
            let mut meta: Vec<u8> = Vec::with_capacity(24 + 32 * d.relocs.len());
            meta.extend_from_slice(&d.align.to_le_bytes());
            meta.extend_from_slice(&(d.bytes.len() as u64).to_le_bytes());
            meta.extend_from_slice(&(d.relocs.len() as u64).to_le_bytes());
            let name = |meta: &mut Vec<u8>, tag: u8, name: &str| {
                meta.push(tag);
                meta.extend_from_slice(&(name.len() as u64).to_le_bytes());
                meta.extend_from_slice(name.as_bytes());
            };
            for r in &d.relocs {
                meta.extend_from_slice(&r.offset.to_le_bytes());
                meta.extend_from_slice(&r.addend.to_le_bytes());
                match r.target {
                    IrSymbol::Func(f) => {
                        let f = decls.func(f);
                        if f.linkage == Linkage::Local {
                            return None;
                        }
                        name(&mut meta, b'f', &f.name);
                    }
                    IrSymbol::Data(t) => {
                        let t = dcanon[t.index()] as usize;
                        let td = &decls.datas[t];
                        if is_anon_const(td) {
                            let k = key(decls, dcanon, state, t, depth + 1)?;
                            meta.push(b'c');
                            meta.extend_from_slice(&k.to_le_bytes());
                        } else if td.linkage == Linkage::Local {
                            return None;
                        } else {
                            name(&mut meta, b'd', &td.name);
                        }
                    }
                }
            }
            // Two SipHash values of the same input under different
            // prefixes: a 128-bit key.
            let mut h = [std::collections::hash_map::DefaultHasher::new(), std::collections::hash_map::DefaultHasher::new()];
            h[1].write_u8(0x5a);
            for h in &mut h {
                h.write(&meta);
                h.write(&d.bytes);
            }
            Some(((h[0].finish() as u128) << 64) | h[1].finish() as u128)
        })();
        state[i] = State::Done(k);
        k
    }
    let mut state = vec![State::New; decls.datas.len()];
    (0..decls.datas.len())
        .map(|i| if dcanon[i] == i as u32 { key(decls, dcanon, &mut state, i, 0) } else { None })
        .collect()
}
