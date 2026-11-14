//! ELF64 relocatable objects (AArch64 Linux) on top of the `object` crate.
//!
//! * Every function and data object gets its own section (`.text.<name>`,
//!   `.rodata.<name>`, ...), so `--gc-sections` drops what the link does not
//!   reach. `Weak` definitions are weak symbols without a COMDAT group (the
//!   `object` crate leaves relocation sections out of groups, which GNU ld
//!   rejects): the linker binds every reference to one copy and garbage
//!   collection drops the sections of the others.
//! * Symbols carry no prefix. `Import` declarations only become undefined
//!   symbols when a relocation refers to them: an unused declaration must
//!   not make the link fail.
//! * Unwind information is `.eh_frame` (see [`eh_frame`]); there is no LSDA
//!   (Forge compiles for `panic=abort`), the tables serve backtraces,
//!   debuggers and profilers.
//! * `.note.GNU-stack` marks the stack non-executable.

use forge_codegen::{Arch, CompiledFunction, RelocKind, RelocTarget, Triple, UnwindInfo};
use forge_ir::{DataKind, FuncId, Linkage, ModuleDecls, Symbol as IrSymbol};
use object::write::{Object, Relocation, SectionId, StandardSection, Symbol, SymbolId, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind, SymbolScope, elf,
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

fn undefined(name: &str, kind: SymbolKind) -> Symbol {
    Symbol {
        name: name.as_bytes().to_vec(),
        value: 0,
        size: 0,
        kind,
        scope: SymbolScope::Unknown,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    }
}

/// Lazily created symbols of the module's declarations.
struct Symbols<'a> {
    decls: &'a ModuleDecls,
    funcs: Vec<Option<SymbolId>>,
    datas: Vec<Option<SymbolId>>,
    /// Library-call symbols (memcpy, __udivti3, ...) that no declaration names.
    extra: FxHashMap<&'static str, SymbolId>,
}

impl Symbols<'_> {
    fn func(&mut self, obj: &mut Object<'_>, f: FuncId) -> SymbolId {
        let decls = self.decls;
        *self.funcs[f.index()].get_or_insert_with(|| obj.add_symbol(undefined(&decls.func(f).name, SymbolKind::Text)))
    }
    fn data(&mut self, obj: &mut Object<'_>, d: forge_ir::DataId) -> SymbolId {
        let decl = self.decls.data(d);
        let kind = if decl.kind == DataKind::ThreadLocal { SymbolKind::Tls } else { SymbolKind::Data };
        *self.datas[d.index()].get_or_insert_with(|| obj.add_symbol(undefined(&decl.name, kind)))
    }
    fn target(&mut self, obj: &mut Object<'_>, t: RelocTarget) -> SymbolId {
        match t {
            RelocTarget::Func(f) => self.func(obj, f),
            RelocTarget::Data(d) => self.data(obj, d),
            RelocTarget::LibCall(lc) => {
                let n = lc.symbol_name();
                if let Some(f) = self.decls.func_by_name(n) {
                    return self.func(obj, f);
                }
                *self.extra.entry(n).or_insert_with(|| obj.add_symbol(undefined(n, SymbolKind::Text)))
            }
        }
    }
}

pub(crate) fn write(
    triple: &Triple,
    decls: &ModuleDecls,
    funcs: &[(FuncId, CompiledFunction)],
    opts: &ObjectOptions,
) -> Result<Vec<u8>, ObjectError> {
    if triple.arch != Arch::Aarch64 {
        return Err(ObjectError(format!("ELF for {:?} is not supported yet", triple.arch)));
    }
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let mut syms =
        Symbols { decls, funcs: vec![None; decls.funcs.len()], datas: vec![None; decls.datas.len()], extra: FxHashMap::default() };

    // Functions: one section each.
    let mut func_sec: Vec<SectionId> = Vec::with_capacity(funcs.len());
    for (id, cf) in funcs {
        let d = decls.func(*id);
        if syms.funcs[id.index()].is_some() {
            return Err(ObjectError(format!("function {} compiled twice", d.name)));
        }
        let (scope, weak) = scope_of(d.linkage);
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
        syms.funcs[id.index()] = Some(sym);
        let sec = obj.add_subsection(StandardSection::Text, d.name.as_bytes());
        obj.add_symbol_data(sym, sec, &cf.code, cf.align.max(4) as u64);
        func_sec.push(sec);
    }

    // Data objects: one section each.
    let mut data_sec: Vec<Option<SectionId>> = vec![None; decls.datas.len()];
    for (i, d) in decls.datas.iter().enumerate() {
        if d.linkage == Linkage::Import {
            continue;
        }
        let tls = d.kind == DataKind::ThreadLocal;
        let (scope, weak) = scope_of(d.linkage);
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
        syms.datas[i] = Some(sym);
        let align = d.align.max(1) as u64;
        let all_zero = d.relocs.is_empty() && d.bytes.iter().all(|&b| b == 0);
        let std = match d.kind {
            DataKind::ReadOnly if d.relocs.is_empty() => StandardSection::ReadOnlyData,
            DataKind::ReadOnly => StandardSection::ReadOnlyDataWithRel,
            DataKind::Writable => StandardSection::Data,
            DataKind::Zeroed => StandardSection::UninitializedData,
            DataKind::ThreadLocal if all_zero => StandardSection::UninitializedTls,
            DataKind::ThreadLocal => StandardSection::Tls,
        };
        let sec = obj.add_subsection(std, d.name.as_bytes());
        if matches!(std, StandardSection::UninitializedData | StandardSection::UninitializedTls) {
            obj.add_symbol_bss(sym, sec, d.bytes.len() as u64, align);
        } else {
            obj.add_symbol_data(sym, sec, &d.bytes, align);
        }
        data_sec[i] = Some(sec);
    }

    // Code relocations.
    for (k, (id, cf)) in funcs.iter().enumerate() {
        for r in &cf.relocs {
            let at = r.offset as usize;
            let word = cf.code.get(at..at + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).unwrap_or(0);
            let r_type = aarch64_reloc(r.kind, word)
                .ok_or_else(|| ObjectError(format!("{}: relocation {:?} on {word:#010x} has no ELF form", decls.func(*id).name, r.kind)))?;
            let symbol = syms.target(&mut obj, r.target);
            obj.add_relocation(
                func_sec[k],
                Relocation { offset: r.offset as u64, symbol, addend: r.addend, flags: RelocationFlags::Elf { r_type } },
            )
            .map_err(|e| ObjectError(e.to_string()))?;
        }
    }

    // Data relocations.
    for (i, d) in decls.datas.iter().enumerate() {
        let Some(sec) = data_sec[i] else { continue };
        for r in &d.relocs {
            let symbol = match r.target {
                IrSymbol::Func(f) => syms.func(&mut obj, f),
                IrSymbol::Data(t) => syms.data(&mut obj, t),
            };
            obj.add_relocation(
                sec,
                Relocation {
                    offset: r.offset as u64,
                    symbol,
                    addend: r.addend,
                    flags: RelocationFlags::Elf { r_type: elf::R_AARCH64_ABS64 },
                },
            )
            .map_err(|e| ObjectError(e.to_string()))?;
        }
    }

    if opts.unwind_info && !funcs.is_empty() {
        eh_frame(&mut obj, funcs, &func_sec)?;
    }

    // Non-executable stack.
    obj.add_section(Vec::new(), b".note.GNU-stack".to_vec(), SectionKind::Other);

    obj.write().map_err(|e| ObjectError(e.to_string()))
}

/// The ELF relocation type for `kind` applied to the instruction `word`.
/// The ISA's relocation kinds name the field being patched; ELF further
/// splits them by instruction (`bl` vs `b`, `add` vs the scaled offset of a
/// load/store).
fn aarch64_reloc(kind: RelocKind, word: u32) -> Option<u32> {
    Some(match kind {
        RelocKind::Arm64Call26 => {
            if word >> 31 == 1 {
                elf::R_AARCH64_CALL26
            } else {
                elf::R_AARCH64_JUMP26
            }
        }
        RelocKind::Arm64Page21 => elf::R_AARCH64_ADR_PREL_PG_HI21,
        RelocKind::Arm64PageOff12 => {
            if word & 0x1f00_0000 == 0x1100_0000 {
                elf::R_AARCH64_ADD_ABS_LO12_NC
            } else if word & 0x3b00_0000 == 0x3900_0000 {
                // Load/store with a scaled unsigned offset: the scale is
                // the access size (SIMD&FP 128-bit: size 00, opc 1x).
                let size = word >> 30;
                let vector = word & (1 << 26) != 0;
                match (size, vector && word & (1 << 23) != 0) {
                    (0, true) => elf::R_AARCH64_LDST128_ABS_LO12_NC,
                    (0, false) => elf::R_AARCH64_LDST8_ABS_LO12_NC,
                    (1, _) => elf::R_AARCH64_LDST16_ABS_LO12_NC,
                    (2, _) => elf::R_AARCH64_LDST32_ABS_LO12_NC,
                    _ => elf::R_AARCH64_LDST64_ABS_LO12_NC,
                }
            } else {
                return None;
            }
        }
        RelocKind::Arm64GotPage21 => elf::R_AARCH64_ADR_GOT_PAGE,
        RelocKind::Arm64GotPageOff12 => elf::R_AARCH64_LD64_GOT_LO12_NC,
        RelocKind::Arm64TlsDescPage21 => elf::R_AARCH64_TLSDESC_ADR_PAGE21,
        RelocKind::Arm64TlsDescLd64Lo12 => elf::R_AARCH64_TLSDESC_LD64_LO12,
        RelocKind::Arm64TlsDescAddLo12 => elf::R_AARCH64_TLSDESC_ADD_LO12,
        RelocKind::Arm64TlsDescCall => elf::R_AARCH64_TLSDESC_CALL,
        RelocKind::Abs64 => elf::R_AARCH64_ABS64,
        // Mach-O thread-local variable descriptors.
        RelocKind::Arm64TlvPage21 | RelocKind::Arm64TlvPageOff12 => return None,
        #[allow(unreachable_patterns)]
        _ => return None,
    })
}

// ------------------------------------------------------------- .eh_frame

const DW_CFA_NOP: u8 = 0x00;
const DW_CFA_ADVANCE_LOC: u8 = 0x40;
const DW_CFA_OFFSET: u8 = 0x80;
const DW_CFA_OFFSET_EXTENDED: u8 = 0x05;
const DW_CFA_DEF_CFA: u8 = 0x0c;
const DW_CFA_DEF_CFA_OFFSET: u8 = 0x0e;
/// DW_EH_PE_pcrel | DW_EH_PE_sdata4
const PTR_ENC: u8 = 0x1b;
const DW_SP: u8 = 31;
const DW_FP: u8 = 29;
const DW_LR: u8 = 30;
/// Code is 4-byte instructions; saved registers are 8-byte slots below the CFA.
const CODE_ALIGN: u8 = 4;
const DATA_ALIGN: i64 = -8;

fn uleb(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

/// `reg` is saved at CFA - `below` (a positive multiple of 8).
fn cfa_offset(out: &mut Vec<u8>, reg: u8, below: u32) {
    let factored = (below as i64 / -DATA_ALIGN) as u64;
    if reg < 64 {
        out.push(DW_CFA_OFFSET | reg);
    } else {
        out.push(DW_CFA_OFFSET_EXTENDED);
        uleb(out, reg as u64);
    }
    uleb(out, factored);
}

/// The DWARF register number of the first register of a callee-saved pair
/// (and its partner right after it): x19..x28, then d8..d15 (v8 is 72).
const PAIRS: [(u32, u8); 9] =
    [(0x001, 19), (0x002, 21), (0x004, 23), (0x008, 25), (0x010, 27), (0x100, 72), (0x200, 74), (0x400, 76), (0x800, 78)];

/// The call frame instructions of an AArch64 function, from its compact
/// unwind encoding. The backend's frames have one shape (`emit.rs`, the same
/// one Mach-O compact unwind's FRAME mode describes), so the encoding is the
/// whole frame description:
///
/// ```text
///   stp  b_n, a_n, [sp, #-(16 + cs)]!     // or stp x29, x30, [sp, #-16]!
///   stp  b_k, a_k, [sp, #cs - 16(k+1)]    // remaining pairs, k = 0..n-1
///   stp  x29, x30, [sp, #cs]
///   add  x29, sp, #cs                     // CFA = x29 + 16 from here on
/// ```
///
/// Pair k is saved with `a` at fp - 16k - 8 and `b` at fp - 16k - 16. Each
/// prologue instruction gets its own row, so the tables are exact at every
/// instruction but the epilogue (which compact unwind does not describe
/// either).
fn aarch64_cfi(enc: u32) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    match enc & 0x0f00_0000 {
        // Frameless leaf with no stack: the CIE's `CFA = sp` holds throughout.
        0x0200_0000 if enc & 0x00ff_f000 == 0 => return Some(out),
        0x0400_0000 => {}
        _ => return None,
    }
    let pairs: Vec<u8> = PAIRS.iter().filter(|(bit, _)| enc & bit != 0).map(|&(_, r)| r).collect();
    let n = pairs.len() as u32;
    let cs = 16 * n;
    let save_pair = |out: &mut Vec<u8>, k: u32| {
        let a = pairs[k as usize];
        cfa_offset(out, a, 24 + 16 * k);
        cfa_offset(out, a + 1, 32 + 16 * k);
    };
    let save_fp_lr = |out: &mut Vec<u8>| {
        cfa_offset(out, DW_FP, 16);
        cfa_offset(out, DW_LR, 8);
    };
    // After the first instruction: sp moved by the whole register area.
    out.push(DW_CFA_ADVANCE_LOC | 1);
    out.push(DW_CFA_DEF_CFA_OFFSET);
    uleb(&mut out, (16 + cs) as u64);
    if n == 0 {
        save_fp_lr(&mut out);
    } else {
        save_pair(&mut out, n - 1);
        for k in 0..n - 1 {
            out.push(DW_CFA_ADVANCE_LOC | 1);
            save_pair(&mut out, k);
        }
        out.push(DW_CFA_ADVANCE_LOC | 1);
        save_fp_lr(&mut out);
    }
    // After `add x29, sp, #cs`.
    out.push(DW_CFA_ADVANCE_LOC | 1);
    out.push(DW_CFA_DEF_CFA);
    uleb(&mut out, DW_FP as u64);
    uleb(&mut out, 16);
    Some(out)
}

fn pad8(out: &mut Vec<u8>, start: usize) {
    while (out.len() - start) % 8 != 0 {
        out.push(DW_CFA_NOP);
    }
}

/// Writes `.eh_frame`: one CIE and an FDE per function. FDEs address their
/// function through its section symbol (pc-relative, `R_AARCH64_PREL32`),
/// so the linker drops the FDE along with a discarded function section.
fn eh_frame(obj: &mut Object<'_>, funcs: &[(FuncId, CompiledFunction)], func_sec: &[SectionId]) -> Result<(), ObjectError> {
    let mut data: Vec<u8> = Vec::with_capacity(32 + 40 * funcs.len());
    // CIE.
    data.extend_from_slice(&0u32.to_le_bytes()); // length, patched below
    data.extend_from_slice(&0u32.to_le_bytes()); // CIE id
    data.push(1); // version
    data.extend_from_slice(b"zR\0");
    uleb(&mut data, CODE_ALIGN as u64);
    data.push((DATA_ALIGN & 0x7f) as u8); // sleb128(-8)
    uleb(&mut data, DW_LR as u64); // return address register
    uleb(&mut data, 1); // augmentation data length
    data.push(PTR_ENC);
    data.push(DW_CFA_DEF_CFA);
    uleb(&mut data, DW_SP as u64);
    uleb(&mut data, 0);
    pad8(&mut data, 0);
    let cie_len = (data.len() - 4) as u32;
    data[0..4].copy_from_slice(&cie_len.to_le_bytes());

    let mut relocs: Vec<(u64, SectionId)> = Vec::with_capacity(funcs.len());
    for (k, (_, cf)) in funcs.iter().enumerate() {
        let UnwindInfo::CompactUnwind(enc) = cf.unwind else { continue };
        let Some(cfi) = aarch64_cfi(enc) else {
            return Err(ObjectError(format!("unwind encoding {enc:#x} has no DWARF form")));
        };
        let start = data.len();
        data.extend_from_slice(&0u32.to_le_bytes()); // length, patched below
        data.extend_from_slice(&((start + 4) as u32).to_le_bytes()); // distance back to the CIE
        relocs.push((data.len() as u64, func_sec[k]));
        data.extend_from_slice(&0u32.to_le_bytes()); // pc begin (relocated)
        data.extend_from_slice(&(cf.code.len() as u32).to_le_bytes()); // pc range
        data.push(0); // augmentation data length
        data.extend_from_slice(&cfi);
        pad8(&mut data, start);
        let len = (data.len() - start - 4) as u32;
        data[start..start + 4].copy_from_slice(&len.to_le_bytes());
    }
    let sec = obj.add_section(Vec::new(), b".eh_frame".to_vec(), SectionKind::ReadOnlyData);
    obj.set_section_data(sec, data, 8);
    for (at, fsec) in relocs {
        let symbol = obj.section_symbol(fsec);
        obj.add_relocation(
            sec,
            Relocation { offset: at, symbol, addend: 0, flags: RelocationFlags::Elf { r_type: elf::R_AARCH64_PREL32 } },
        )
        .map_err(|e| ObjectError(e.to_string()))?;
    }
    Ok(())
}
