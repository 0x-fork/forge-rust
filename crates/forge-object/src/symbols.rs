//! Symbols of a module's declarations, created on first use (ELF and COFF
//! writers). `Import` declarations only become undefined symbols when a
//! relocation refers to them: an unused declaration must not make the link
//! fail.

use forge_codegen::RelocTarget;
use forge_ir::{DataId, DataKind, FuncId, ModuleDecls};
use object::write::{Object, Symbol, SymbolId, SymbolSection};
use object::{SymbolFlags, SymbolKind, SymbolScope};
use rustc_hash::FxHashMap;

pub(crate) struct Symbols<'a> {
    decls: &'a ModuleDecls,
    /// Scope given to undefined symbols.
    undefined_scope: SymbolScope,
    /// Per function declaration; the writer fills in the defined ones.
    pub(crate) funcs: Vec<Option<SymbolId>>,
    /// Per data declaration; the writer fills in the defined ones.
    pub(crate) datas: Vec<Option<SymbolId>>,
    /// Runtime-library symbols (memcpy, __udivti3, ...) that no declaration names.
    extra: FxHashMap<&'static str, SymbolId>,
}

impl<'a> Symbols<'a> {
    pub(crate) fn new(decls: &'a ModuleDecls, undefined_scope: SymbolScope) -> Self {
        Symbols {
            decls,
            undefined_scope,
            funcs: vec![None; decls.funcs.len()],
            datas: vec![None; decls.datas.len()],
            extra: FxHashMap::default(),
        }
    }

    fn undefined(&self, name: &str, kind: SymbolKind) -> Symbol {
        Symbol {
            name: name.as_bytes().to_vec(),
            value: 0,
            size: 0,
            kind,
            scope: self.undefined_scope,
            weak: false,
            section: SymbolSection::Undefined,
            flags: SymbolFlags::None,
        }
    }

    pub(crate) fn func(&mut self, obj: &mut Object<'_>, f: FuncId) -> SymbolId {
        if let Some(s) = self.funcs[f.index()] {
            return s;
        }
        let s = obj.add_symbol(self.undefined(&self.decls.func(f).name, SymbolKind::Text));
        self.funcs[f.index()] = Some(s);
        s
    }

    pub(crate) fn data(&mut self, obj: &mut Object<'_>, d: DataId) -> SymbolId {
        if let Some(s) = self.datas[d.index()] {
            return s;
        }
        let decl = self.decls.data(d);
        let kind = if decl.kind == DataKind::ThreadLocal { SymbolKind::Tls } else { SymbolKind::Data };
        let s = obj.add_symbol(self.undefined(&decl.name, kind));
        self.datas[d.index()] = Some(s);
        s
    }

    pub(crate) fn target(&mut self, obj: &mut Object<'_>, t: RelocTarget) -> SymbolId {
        match t {
            RelocTarget::Func(f) => self.func(obj, f),
            RelocTarget::Data(d) => self.data(obj, d),
            RelocTarget::LibCall(lc) => {
                let n = lc.symbol_name();
                if let Some(f) = self.decls.func_by_name(n) {
                    return self.func(obj, f);
                }
                if let Some(d) = self.decls.data_by_name(n) {
                    return self.data(obj, d);
                }
                if let Some(&s) = self.extra.get(n) {
                    return s;
                }
                let kind = if lc == forge_codegen::LibCall::WinTlsIndex { SymbolKind::Data } else { SymbolKind::Text };
                let s = obj.add_symbol(self.undefined(n, kind));
                self.extra.insert(n, s);
                s
            }
        }
    }
}
