//! Mach-O (arm64) object writing on top of the `object` crate.

use forge_codegen::{Arch, CompiledFunction, RelocKind, RelocTarget, Triple, UnwindInfo};
use forge_ir::{DataId, DataKind, FuncId, Linkage, ModuleDecls, Symbol as IrSymbol};
use object::write::{MachOBuildVersion, Object, Relocation, SectionId, StandardSection, Symbol, SymbolId, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationEncoding, RelocationFlags, RelocationKind, SectionKind, SymbolFlags,
    SymbolKind, SymbolScope, macho,
};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

use crate::{ObjectError, ObjectOptions};

fn scope_of(l: Linkage) -> (SymbolScope, bool) {
    match l {
        Linkage::Export | Linkage::Import => (SymbolScope::Dynamic, false),
        Linkage::Hidden => (SymbolScope::Linkage, false),
        Linkage::Local => (SymbolScope::Compilation, false),
        Linkage::Weak => (SymbolScope::Dynamic, true),
    }
}

/// Mach-O relocation type of an x86-64 relocation kind.
fn x86_reloc_type(kind: RelocKind) -> Option<u8> {
    Some(match kind {
        RelocKind::X86CallPc32 => macho::X86_64_RELOC_BRANCH,
        RelocKind::X86PcRel32 => macho::X86_64_RELOC_SIGNED,
        RelocKind::X86GotPcRel32 => macho::X86_64_RELOC_GOT_LOAD,
        RelocKind::X86TlvPcRel32 => macho::X86_64_RELOC_TLV,
        _ => return None,
    })
}

/// Name prefix of the anonymous constant allocations made by the rustc
/// frontend (string literals, vtables, promoted constants). Their address
/// is not significant, so identical ones are merged, and their symbols are
/// linker-private (`l` prefix): the linker still sees one atom per
/// allocation (dead stripping) but leaves them out of the linked symbol
/// table, as it does for LLVM's `l_anon.*` constants.
const ANON_DATA_PREFIX: &str = "__forge_alloc.";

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
fn fold_identical(decls: &ModuleDecls, funcs: &[(FuncId, CompiledFunction)], enabled: bool) -> (Vec<u32>, Vec<u32>) {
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
            let mut seen: FxHashMap<(&[u8], Vec<forge_codegen::Reloc>, UnwindInfo, &[u8], u32), u32> = FxHashMap::default();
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
            let mut seen: FxHashMap<(&[u8], Vec<forge_ir::DataReloc>, u32), u32> = FxHashMap::default();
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

pub(crate) fn write(
    triple: &Triple,
    decls: &ModuleDecls,
    funcs: &[(FuncId, CompiledFunction)],
    opts: &ObjectOptions,
) -> Result<Vec<u8>, ObjectError> {
    let x86 = triple.arch == Arch::X86_64;
    let arch = if x86 { Architecture::X86_64 } else { Architecture::Aarch64 };
    let mut obj = Object::new(BinaryFormat::MachO, arch, Endianness::Little);
    obj.set_subsections_via_symbols();
    let mut bv = MachOBuildVersion::default();
    bv.platform = macho::PLATFORM_MACOS;
    let (maj, min, patch) = triple.os_version.unwrap_or(if x86 { (10, 12, 0) } else { (11, 0, 0) });
    bv.minos = ((maj as u32) << 16) | ((min as u32) << 8) | patch as u32;
    bv.sdk = bv.minos;
    obj.set_macho_build_version(bv);

    let text = obj.section_id(StandardSection::Text);
    let mut names: FxHashMap<&str, SymbolId> = FxHashMap::default();

    // Function symbols.
    let mut defined = vec![false; decls.funcs.len()];
    for (id, _) in funcs {
        if defined[id.index()] {
            return Err(ObjectError(format!("function {} compiled twice", decls.func(*id).name)));
        }
        defined[id.index()] = true;
    }
    let (fcanon, dcanon) = fold_identical(decls, funcs, opts.fold_identical);
    // A folded local function has no symbol of its own: references go to
    // its representative. Other folded functions are aliases of it.
    let mut folded_local: Vec<Option<FuncId>> = vec![None; decls.funcs.len()];
    for (k, (id, _)) in funcs.iter().enumerate() {
        if fcanon[k] != k as u32 && decls.func(*id).linkage == Linkage::Local {
            folded_local[id.index()] = Some(funcs[fcanon[k] as usize].0);
        }
    }
    let mut own_sym: Vec<Option<SymbolId>> = Vec::with_capacity(decls.funcs.len());
    for (i, d) in decls.funcs.iter().enumerate() {
        if folded_local[i].is_some() {
            own_sym.push(None);
            continue;
        }
        let (scope, weak) = if defined[i] { scope_of(d.linkage) } else { (SymbolScope::Dynamic, false) };
        let sym = obj.add_symbol(Symbol {
            name: d.name.as_bytes().to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Text,
            scope,
            weak,
            section: SymbolSection::Undefined,
            flags: SymbolFlags::None,
        });
        names.insert(&d.name, sym);
        own_sym.push(Some(sym));
    }
    let mut func_sym: Vec<SymbolId> = Vec::with_capacity(decls.funcs.len());
    for (i, d) in decls.funcs.iter().enumerate() {
        let sym = own_sym[folded_local[i].map_or(i, |rep| rep.index())].expect("representative has a symbol");
        if folded_local[i].is_some() {
            names.insert(&d.name, sym);
        }
        func_sym.push(sym);
    }
    // Data symbols.
    let mut data_sym: Vec<SymbolId> = Vec::with_capacity(decls.datas.len());
    for (i, d) in decls.datas.iter().enumerate() {
        if dcanon[i] != i as u32 {
            let sym = data_sym[dcanon[i] as usize];
            names.insert(&d.name, sym);
            data_sym.push(sym);
            continue;
        }
        let tls = d.kind == DataKind::ThreadLocal;
        let (scope, weak) = if d.linkage == Linkage::Import { (SymbolScope::Dynamic, false) } else { scope_of(d.linkage) };
        let sym = obj.add_symbol(Symbol {
            name: d.name.as_bytes().to_vec(),
            value: 0,
            size: 0,
            kind: if tls { SymbolKind::Tls } else { SymbolKind::Data },
            scope,
            weak,
            section: SymbolSection::Undefined,
            flags: SymbolFlags::None,
        });
        if d.linkage == Linkage::Local && d.name.starts_with(ANON_DATA_PREFIX) {
            obj.symbol_mut(sym).name.insert(0, b'l');
        }
        names.insert(&d.name, sym);
        data_sym.push(sym);
    }

    // Code.
    let mut func_off: Vec<(u64, u64)> = Vec::with_capacity(funcs.len());
    for (k, (id, cf)) in funcs.iter().enumerate() {
        if fcanon[k] != k as u32 {
            let (off, len) = func_off[fcanon[k] as usize];
            if folded_local[id.index()].is_none() {
                obj.set_symbol_data(func_sym[id.index()], text, off, len);
            }
            func_off.push((off, len));
            continue;
        }
        let off = obj.add_symbol_data(func_sym[id.index()], text, &cf.code, cf.align.max(4) as u64);
        func_off.push((off, cf.code.len() as u64));
    }

    // Data contents.
    let mut data_off: Vec<Option<(SectionId, u64)>> = vec![None; decls.datas.len()];
    for (i, d) in decls.datas.iter().enumerate() {
        if d.linkage == Linkage::Import || dcanon[i] != i as u32 {
            continue;
        }
        let align = d.align.max(1) as u64;
        let all_zero = d.relocs.is_empty() && d.bytes.iter().all(|&b| b == 0);
        let sec = match d.kind {
            DataKind::ReadOnly if d.relocs.is_empty() => StandardSection::ReadOnlyData,
            DataKind::ReadOnly => StandardSection::ReadOnlyDataWithRel,
            DataKind::Writable => StandardSection::Data,
            DataKind::Zeroed => StandardSection::UninitializedData,
            DataKind::ThreadLocal if all_zero => StandardSection::UninitializedTls,
            DataKind::ThreadLocal => StandardSection::Tls,
        };
        let sec_id = obj.section_id(sec);
        let off = if matches!(sec, StandardSection::UninitializedData | StandardSection::UninitializedTls) {
            obj.add_symbol_bss(data_sym[i], sec_id, d.bytes.len() as u64, align)
        } else {
            obj.add_symbol_data(data_sym[i], sec_id, &d.bytes, align)
        };
        data_off[i] = Some((sec_id, off));
    }

    // Library-call symbols (memcpy, __udivti3, ...), shared with
    // same-named declarations.
    let mut extra: FxHashMap<&'static str, SymbolId> = FxHashMap::default();
    let mut sym_for = |obj: &mut Object<'_>, t: RelocTarget| -> SymbolId {
        match t {
            RelocTarget::Func(f) => func_sym[f.index()],
            RelocTarget::Data(d) => data_sym[d.index()],
            RelocTarget::LibCall(lc) => {
                let n = lc.symbol_name();
                if let Some(&s) = names.get(n) {
                    return s;
                }
                *extra.entry(n).or_insert_with(|| {
                    obj.add_symbol(Symbol {
                        name: n.as_bytes().to_vec(),
                        value: 0,
                        size: 0,
                        kind: SymbolKind::Text,
                        scope: SymbolScope::Dynamic,
                        weak: false,
                        section: SymbolSection::Undefined,
                        flags: SymbolFlags::None,
                    })
                })
            }
        }
    };

    // Code relocations.
    for (k, (_, cf)) in funcs.iter().enumerate() {
        if fcanon[k] != k as u32 {
            continue;
        }
        let base = func_off[k].0;
        for r in &cf.relocs {
            let symbol = sym_for(&mut obj, r.target);
            if let Some(r_type) = x86_reloc_type(r.kind) {
                // RIP-relative 32-bit field ending the instruction: the
                // addend is relative to the end of the field.
                obj.add_relocation(
                    text,
                    Relocation {
                        offset: base + r.offset as u64,
                        symbol,
                        addend: r.addend - 4,
                        flags: RelocationFlags::MachO { r_type, r_pcrel: true, r_length: 2 },
                    },
                )
                .map_err(|e| ObjectError(e.to_string()))?;
                continue;
            }
            let (r_type, r_pcrel) = match r.kind {
                RelocKind::Arm64Call26 => (macho::ARM64_RELOC_BRANCH26, true),
                RelocKind::Arm64Page21 => (macho::ARM64_RELOC_PAGE21, true),
                RelocKind::Arm64PageOff12 => (macho::ARM64_RELOC_PAGEOFF12, false),
                RelocKind::Arm64GotPage21 => (macho::ARM64_RELOC_GOT_LOAD_PAGE21, true),
                RelocKind::Arm64GotPageOff12 => (macho::ARM64_RELOC_GOT_LOAD_PAGEOFF12, false),
                RelocKind::Arm64TlvPage21 => (macho::ARM64_RELOC_TLVP_LOAD_PAGE21, true),
                RelocKind::Arm64TlvPageOff12 => (macho::ARM64_RELOC_TLVP_LOAD_PAGEOFF12, false),
                RelocKind::Abs64 => (macho::ARM64_RELOC_UNSIGNED, false),
                k => return Err(ObjectError(format!("relocation {k:?} in an arm64 object"))),
            };
            let r_length = if r.kind == RelocKind::Abs64 { 3 } else { 2 };
            if r.addend != 0
                && !matches!(r.kind, RelocKind::Arm64Call26 | RelocKind::Arm64Page21 | RelocKind::Arm64PageOff12)
            {
                return Err(ObjectError(format!("addend not supported on {:?}", r.kind)));
            }
            obj.add_relocation(
                text,
                Relocation {
                    offset: base + r.offset as u64,
                    symbol,
                    addend: r.addend,
                    flags: RelocationFlags::MachO { r_type, r_pcrel, r_length },
                },
            )
            .map_err(|e| ObjectError(e.to_string()))?;
        }
    }

    // Data relocations.
    for (i, d) in decls.datas.iter().enumerate() {
        let Some((sec, off)) = data_off[i] else { continue };
        for r in &d.relocs {
            let symbol = match r.target {
                IrSymbol::Func(f) => func_sym[f.index()],
                IrSymbol::Data(t) => data_sym[t.index()],
            };
            obj.add_relocation(
                sec,
                Relocation {
                    offset: off + r.offset as u64,
                    symbol,
                    addend: r.addend,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Absolute,
                        encoding: RelocationEncoding::Generic,
                        size: 64,
                    },
                },
            )
            .map_err(|e| ObjectError(e.to_string()))?;
        }
    }

    // Compact unwind.
    if opts.unwind_info && !funcs.is_empty() {
        let cu = obj.add_section(b"__LD".to_vec(), b"__compact_unwind".to_vec(), SectionKind::Debug);
        let text_sym = obj.section_symbol(text);
        // Functions with landing pads: their LSDAs go to
        // `__TEXT,__gcc_except_tab`, and the unwind entry names the
        // personality routine and the LSDA.
        const UNWIND_HAS_LSDA: u32 = 0x4000_0000;
        let mut lsda_relocs: Vec<(u64, usize)> = Vec::new();
        let mut personality_relocs: Vec<u64> = Vec::new();
        let mut data = Vec::with_capacity(funcs.len() * 32);
        let mut relocs = Vec::new();
        for (k, (_, cf)) in funcs.iter().enumerate() {
            if fcanon[k] != k as u32 {
                continue;
            }
            let UnwindInfo::CompactUnwind(mut enc) = cf.unwind else { continue };
            let (off, len) = func_off[k];
            relocs.push((data.len() as u64, off));
            if !cf.lsda.is_empty() {
                enc |= UNWIND_HAS_LSDA;
                personality_relocs.push(data.len() as u64 + 16);
                lsda_relocs.push((data.len() as u64 + 24, k));
            }
            data.extend_from_slice(&0u64.to_le_bytes());
            data.extend_from_slice(&(len as u32).to_le_bytes());
            data.extend_from_slice(&enc.to_le_bytes());
            data.extend_from_slice(&0u64.to_le_bytes());
            data.extend_from_slice(&0u64.to_le_bytes());
        }
        obj.set_section_data(cu, data, 8);
        if !lsda_relocs.is_empty() {
            let et = obj.add_section(b"__TEXT".to_vec(), b"__gcc_except_tab".to_vec(), SectionKind::ReadOnlyData);
            let personality = match decls.personality {
                Some(p) => func_sym[p.index()],
                None => match names.get("rust_eh_personality") {
                    Some(&s) => s,
                    None => obj.add_symbol(Symbol {
                        name: b"rust_eh_personality".to_vec(),
                        value: 0,
                        size: 0,
                        kind: SymbolKind::Text,
                        scope: SymbolScope::Dynamic,
                        weak: false,
                        section: SymbolSection::Undefined,
                        flags: SymbolFlags::None,
                    }),
                },
            };
            let abs = RelocationFlags::Generic {
                kind: RelocationKind::Absolute,
                encoding: RelocationEncoding::Generic,
                size: 64,
            };
            for (n, (at, k)) in lsda_relocs.into_iter().enumerate() {
                // One local symbol per table: its own atom for the linker.
                let sym = obj.add_symbol(Symbol {
                    name: format!("GCC_except_table{n}").into_bytes(),
                    value: 0,
                    size: 0,
                    kind: SymbolKind::Data,
                    scope: SymbolScope::Compilation,
                    weak: false,
                    section: SymbolSection::Undefined,
                    flags: SymbolFlags::None,
                });
                // Linker-private: not in the linked symbol table.
                obj.symbol_mut(sym).name = format!("lGCC_except_table{n}").into_bytes();
                obj.add_symbol_data(sym, et, &funcs[k].1.lsda, 4);
                obj.add_relocation(cu, Relocation { offset: at, symbol: sym, addend: 0, flags: abs })
                    .map_err(|e| ObjectError(e.to_string()))?;
            }
            for at in personality_relocs {
                obj.add_relocation(cu, Relocation { offset: at, symbol: personality, addend: 0, flags: abs })
                    .map_err(|e| ObjectError(e.to_string()))?;
            }
        }
        for (at, func_off) in relocs {
            obj.add_relocation(
                cu,
                Relocation {
                    offset: at,
                    symbol: text_sym,
                    addend: func_off as i64,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Absolute,
                        encoding: RelocationEncoding::Generic,
                        size: 64,
                    },
                },
            )
            .map_err(|e| ObjectError(e.to_string()))?;
        }
    }

    obj.write().map_err(|e| ObjectError(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use forge_codegen::{Reloc, RelocKind as K};
    use object::{Object as _, ObjectSection as _, ObjectSymbol as _};

    // `a` and `b` load identical anonymous constants and are identical
    // themselves; `c` and `d` only differ by which of them they call, `w`
    // is weak, `e` loads another constant.
    const IR: &str = r#"
data @__forge_alloc.0 local rodata align 1 = "hi\00"
data @__forge_alloc.1 local rodata align 1 = "hi\00"
data @__forge_alloc.2 local rodata align 1 = "ho\00"
data @named local rodata align 1 = "hi\00"
func @a(i64) -> i64 local {
block0(v0: i64):
  return v0
}
func @b(i64) -> i64 local {
block0(v0: i64):
  return v0
}
func @c(i64) -> i64 hidden {
block0(v0: i64):
  return v0
}
func @d(i64) -> i64 export {
block0(v0: i64):
  return v0
}
func @w(i64) -> i64 weak {
block0(v0: i64):
  return v0
}
func @e(i64) -> i64 local {
block0(v0: i64):
  return v0
}
"#;

    fn build(fold: bool) -> Vec<u8> {
        let m = forge_ir::parse::parse_module(IR).unwrap();
        let d = &m.decls;
        let func = |n: &str| d.func_by_name(n).unwrap();
        let data = |n: &str| RelocTarget::Data(d.data_by_name(n).unwrap());
        let cf = |words: &[u32], relocs: Vec<Reloc>| CompiledFunction {
            code: words.iter().flat_map(|w| w.to_le_bytes()).collect(),
            relocs,
            align: 4,
            unwind: UnwindInfo::CompactUnwind(0x0200_0000),
            num_insts: words.len() as u32,
            lsda: Vec::new(),
        };
        let load = |alloc: &str| {
            vec![
                Reloc { offset: 0, kind: K::Arm64Page21, target: data(alloc), addend: 0 },
                Reloc { offset: 4, kind: K::Arm64PageOff12, target: data(alloc), addend: 0 },
            ]
        };
        let call = |f: &str| vec![Reloc { offset: 0, kind: K::Arm64Call26, target: RelocTarget::Func(func(f)), addend: 0 }];
        const LOAD: [u32; 3] = [0x9000_0000, 0x9100_0000, 0xD65F_03C0];
        const CALL: [u32; 1] = [0x1400_0000];
        let funcs = vec![
            (func("a"), cf(&LOAD, load("__forge_alloc.0"))),
            (func("b"), cf(&LOAD, load("__forge_alloc.1"))),
            (func("c"), cf(&CALL, call("a"))),
            (func("d"), cf(&CALL, call("b"))),
            (func("w"), cf(&CALL, call("a"))),
            (func("e"), cf(&LOAD, load("__forge_alloc.2"))),
        ];
        let triple = Triple::parse("aarch64-apple-darwin").unwrap();
        write(&triple, d, &funcs, &ObjectOptions { unwind_info: true, fold_identical: fold }).unwrap()
    }

    #[test]
    fn identical_code_folding() {
        let section_size = |obj: &object::File<'_>, name: &str| obj.section_by_name(name).unwrap().size();
        let plain = build(false);
        let plain = object::File::parse(&*plain).unwrap();
        assert_eq!(section_size(&plain, "__text"), 3 * 12 + 3 * 4);
        assert_eq!(section_size(&plain, "__const"), 4 * 3);
        assert_eq!(section_size(&plain, "__compact_unwind"), 6 * 32);

        let bytes = build(true);
        let obj = object::File::parse(&*bytes).unwrap();
        // a = b; c = d (once a = b); w and e stay.
        assert_eq!(section_size(&obj, "__text"), 2 * 12 + 2 * 4);
        // The two identical anonymous "hi" are one; the named one stays.
        assert_eq!(section_size(&obj, "__const"), 3 * 3);
        assert_eq!(section_size(&obj, "__compact_unwind"), 4 * 32);
        let addr = |n: &str| obj.symbols().find(|s| s.name() == Ok(n)).map(|s| s.address());
        // A folded local function has no symbol; an exported one is an alias.
        assert!(addr("_a").is_some() && addr("_b").is_none());
        assert_eq!(addr("_c"), addr("_d"));
        assert!(addr("_d").is_some());
        assert_ne!(addr("_w"), addr("_c"));
        // Anonymous constants are linker-private.
        assert!(addr("l___forge_alloc.0").is_some() && addr("l___forge_alloc.1").is_none());
        assert!(addr("_named").is_some());
    }
}
