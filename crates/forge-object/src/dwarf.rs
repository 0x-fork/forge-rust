//! DWARF line tables (version 4): `.debug_line`, and a compile unit in
//! `.debug_info` / `.debug_abbrev` with one subprogram per function (name,
//! address range, declaration line). Strings are inline (`DW_FORM_string`),
//! so no `.debug_str` and no relocations into it.
//!
//! Each function is its own line-table sequence: the linker is free to
//! move or drop functions.

use forge_ir::{DebugFunc, DebugInfo};
use object::write::{Object, Relocation, SectionId, SymbolId};
use object::{BinaryFormat, RelocationEncoding, RelocationFlags, RelocationKind, SectionKind};

use crate::ObjectError;

/// A function with code of its own in the object.
pub(crate) struct DebugRange<'a> {
    /// The function starts at `sym + addend`. Mach-O: the text section's
    /// symbol and the function's offset (readers of the object take the
    /// addresses as written, without applying relocations).
    pub sym: SymbolId,
    pub addend: i64,
    pub size: u64,
    pub func: &'a DebugFunc,
    /// `(code offset, packed location)` rows, by increasing offset (see
    /// [`forge_ir::pack_loc`]); the function's own line covers the code
    /// before the first row.
    pub rows: &'a [(u32, u32)],
}

fn uleb(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && b & 0x40 == 0) || (v == -1 && b & 0x40 != 0);
        if done {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn cstr(out: &mut Vec<u8>, s: &str) {
    out.extend(s.bytes().filter(|&b| b != 0));
    out.push(0);
}

fn abs(size: u8) -> RelocationFlags {
    RelocationFlags::Generic { kind: RelocationKind::Absolute, encoding: RelocationEncoding::Generic, size }
}

/// `cu_range`: start (symbol and addend) and size of the code all the
/// functions are in, when it is one range (Mach-O: lldb finds the unit of
/// an address by it).
pub(crate) fn emit(
    obj: &mut Object,
    dbg: &DebugInfo,
    fns: &[DebugRange],
    cu_range: Option<(SymbolId, i64, u64)>,
) -> Result<(), ObjectError> {
    if fns.is_empty() {
        return Ok(());
    }
    let macho = obj.format() == BinaryFormat::MachO;
    let mut section = |obj: &mut Object, name: &str| -> SectionId {
        if macho {
            obj.add_section(b"__DWARF".to_vec(), format!("__debug_{name}").into_bytes(), SectionKind::Debug)
        } else {
            obj.add_section(Vec::new(), format!(".debug_{name}").into_bytes(), SectionKind::Debug)
        }
    };
    let abbrev_sec = section(obj, "abbrev");
    let info_sec = section(obj, "info");
    let line_sec = section(obj, "line");
    let err = |e: object::write::Error| ObjectError(e.to_string());

    // ---- .debug_abbrev
    #[rustfmt::skip]
    let mut abbrev: Vec<u8> = vec![
        // 1: DW_TAG_compile_unit, has children
        1, 0x11, 1,
        0x25, 0x08, // producer, string
        0x13, 0x05, // language, data2
        0x03, 0x08, // name, string
        0x1b, 0x08, // comp_dir, string
        0x10, 0x17, // stmt_list, sec_offset
    ];
    if cu_range.is_some() {
        abbrev.extend_from_slice(&[0x11, 0x01, 0x12, 0x06]); // low_pc, addr; high_pc, data4
    }
    #[rustfmt::skip]
    abbrev.extend_from_slice(&[
        0, 0,
        // 2: DW_TAG_subprogram, no children
        2, 0x2e, 0,
        0x11, 0x01, // low_pc, addr
        0x12, 0x06, // high_pc, data4 (size)
        0x03, 0x08, // name, string
        0x6e, 0x08, // linkage_name, string
        0x3a, 0x0f, // decl_file, udata
        0x3b, 0x0f, // decl_line, udata
        0, 0,
        0,
    ]);
    obj.append_section_data(abbrev_sec, &abbrev, 1);

    // ---- .debug_line
    let mut line = Vec::with_capacity(64 + fns.len() * 24);
    line.extend_from_slice(&[0; 4]); // unit_length
    line.extend_from_slice(&4u16.to_le_bytes());
    line.extend_from_slice(&[0; 4]); // header_length
    line.extend_from_slice(&[1, 1, 1, (-5i8) as u8, 14, 13]);
    line.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    line.push(0); // no include directories: names are relative to comp_dir
    for f in &dbg.files {
        cstr(&mut line, f);
        line.extend_from_slice(&[0, 0, 0]);
    }
    line.push(0);
    let header_len = (line.len() - 10) as u32;
    line[6..10].copy_from_slice(&header_len.to_le_bytes());
    let mut line_relocs = Vec::with_capacity(fns.len());
    for r in fns {
        line.extend_from_slice(&[0, 9, 2]); // DW_LNE_set_address
        line_relocs.push((line.len() as u64, r.sym, r.addend));
        line.extend_from_slice(&[0; 8]);
        let (mut file, mut ln, mut at) = (1u32, 1u32, 0u32);
        let first = (0u32, forge_ir::pack_loc(r.func.file, r.func.line));
        let head = r.rows.first().is_none_or(|x| x.0 != 0).then_some(first);
        for &(off, loc) in head.iter().chain(r.rows) {
            let (f, l) = forge_ir::unpack_loc(loc);
            if l == 0 || (f + 1 == file && l == ln && off != 0) {
                continue;
            }
            if off > at {
                line.push(2); // DW_LNS_advance_pc
                uleb(&mut line, (off - at) as u64);
                at = off;
            }
            if f + 1 != file {
                line.push(4); // DW_LNS_set_file
                uleb(&mut line, f as u64 + 1);
                file = f + 1;
            }
            if l != ln {
                line.push(3); // DW_LNS_advance_line
                sleb(&mut line, l as i64 - ln as i64);
                ln = l;
            }
            line.push(1); // DW_LNS_copy
        }
        line.push(2);
        uleb(&mut line, r.size.saturating_sub(at as u64));
        line.extend_from_slice(&[0, 1, 1]); // DW_LNE_end_sequence
    }
    let len = (line.len() - 4) as u32;
    line[0..4].copy_from_slice(&len.to_le_bytes());
    obj.append_section_data(line_sec, &line, 1);
    for (at, sym, addend) in line_relocs {
        obj.add_relocation(line_sec, Relocation { offset: at, symbol: sym, addend, flags: abs(64) }).map_err(err)?;
    }

    // ---- .debug_info
    let mut info = Vec::with_capacity(128 + fns.len() * 96);
    info.extend_from_slice(&[0; 4]); // unit_length
    info.extend_from_slice(&4u16.to_le_bytes());
    let abbrev_at = info.len() as u64;
    info.extend_from_slice(&[0; 4]); // abbrev offset
    info.push(8); // address size
    info.push(1);
    cstr(&mut info, &dbg.producer);
    info.extend_from_slice(&0x1cu16.to_le_bytes()); // DW_LANG_Rust
    cstr(&mut info, &dbg.name);
    cstr(&mut info, &dbg.comp_dir);
    let stmt_at = info.len() as u64;
    info.extend_from_slice(&[0; 4]);
    let mut info_relocs = Vec::with_capacity(fns.len() + 1);
    if let Some((sym, addend, size)) = cu_range {
        info_relocs.push((info.len() as u64, sym, addend));
        info.extend_from_slice(&[0; 8]);
        info.extend_from_slice(&(size as u32).to_le_bytes());
    }
    for r in fns {
        info.push(2);
        info_relocs.push((info.len() as u64, r.sym, r.addend));
        info.extend_from_slice(&[0; 8]);
        info.extend_from_slice(&(r.size as u32).to_le_bytes());
        cstr(&mut info, &r.func.name);
        cstr(&mut info, &r.func.linkage_name);
        uleb(&mut info, r.func.file as u64 + 1);
        uleb(&mut info, r.func.line as u64);
    }
    info.push(0); // end of the unit's children
    let len = (info.len() - 4) as u32;
    info[0..4].copy_from_slice(&len.to_le_bytes());
    obj.append_section_data(info_sec, &info, 1);
    for (at, sym, addend) in info_relocs {
        obj.add_relocation(info_sec, Relocation { offset: at, symbol: sym, addend, flags: abs(64) }).map_err(err)?;
    }
    if !macho {
        // Section offsets are relocated on ELF and COFF (the linker
        // concatenates the sections); Mach-O keeps them as written.
        let a = obj.section_symbol(abbrev_sec);
        let l = obj.section_symbol(line_sec);
        obj.add_relocation(info_sec, Relocation { offset: abbrev_at, symbol: a, addend: 0, flags: abs(32) }).map_err(err)?;
        obj.add_relocation(info_sec, Relocation { offset: stmt_at, symbol: l, addend: 0, flags: abs(32) }).map_err(err)?;
    }
    Ok(())
}
