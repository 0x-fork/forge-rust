//! Mach-O (arm64) object writing on top of the `object` crate.

use forge_codegen::{Arch, CompiledFunction, RelocKind, RelocTarget, Triple, UnwindInfo};
use forge_ir::{DataKind, FuncId, Linkage, ModuleDecls, Symbol as IrSymbol};
use object::write::{MachOBuildVersion, Object, Relocation, SectionId, StandardSection, Symbol, SymbolId, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationEncoding, RelocationFlags, RelocationKind, SectionKind, SymbolFlags,
    SymbolKind, SymbolScope, macho,
};
use rustc_hash::FxHashMap;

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
    let mut func_sym: Vec<SymbolId> = Vec::with_capacity(decls.funcs.len());
    for (i, d) in decls.funcs.iter().enumerate() {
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
        func_sym.push(sym);
    }
    // Data symbols.
    let mut data_sym: Vec<SymbolId> = Vec::with_capacity(decls.datas.len());
    for d in &decls.datas {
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
        names.insert(&d.name, sym);
        data_sym.push(sym);
    }

    // Code.
    let mut func_off: Vec<(u64, u64)> = Vec::with_capacity(funcs.len());
    for (id, cf) in funcs {
        let off = obj.add_symbol_data(func_sym[id.index()], text, &cf.code, cf.align.max(4) as u64);
        func_off.push((off, cf.code.len() as u64));
    }

    // Data contents.
    let mut data_off: Vec<Option<(SectionId, u64)>> = vec![None; decls.datas.len()];
    for (i, d) in decls.datas.iter().enumerate() {
        if d.linkage == Linkage::Import {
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
