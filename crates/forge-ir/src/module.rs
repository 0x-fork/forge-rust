use rustc_hash::FxHashMap;

use crate::entity::*;
use crate::function::Function;
use crate::types::*;

/// Symbol linkage and visibility.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Linkage {
    /// Defined elsewhere.
    Import,
    /// Defined here, visible to other objects and dynamic linking.
    Export,
    /// Defined here, visible to other objects in the same link unit only.
    Hidden,
    /// Defined here, private to this object file.
    Local,
    /// Defined here, may be defined in other objects too; one copy is kept.
    Weak,
}

impl Linkage {
    pub fn is_definition(self) -> bool {
        self != Linkage::Import
    }
    pub fn name(self) -> &'static str {
        match self {
            Linkage::Import => "import",
            Linkage::Export => "export",
            Linkage::Hidden => "hidden",
            Linkage::Local => "local",
            Linkage::Weak => "weak",
        }
    }
    pub fn from_name(s: &str) -> Option<Self> {
        Some(match s {
            "import" => Linkage::Import,
            "export" => Linkage::Export,
            "hidden" => Linkage::Hidden,
            "local" => Linkage::Local,
            "weak" => Linkage::Weak,
            _ => return None,
        })
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug, Default)]
pub enum InlineHint {
    #[default]
    None,
    Hint,
    Always,
    Never,
}

#[derive(Clone, Debug)]
pub struct FuncDecl {
    pub name: String,
    pub sig: Signature,
    pub linkage: Linkage,
    pub inline: InlineHint,
    pub cold: bool,
    /// The function never returns (e.g. panics); calls to it end a path.
    pub noreturn: bool,
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum DataKind {
    /// Read-only constant data.
    ReadOnly,
    /// Writable initialized data.
    Writable,
    /// Zero-initialized writable data (contents bytes are ignored except length).
    Zeroed,
    /// Thread-local data (initialized from contents).
    ThreadLocal,
}

impl DataKind {
    pub fn name(self) -> &'static str {
        match self {
            DataKind::ReadOnly => "rodata",
            DataKind::Writable => "data",
            DataKind::Zeroed => "bss",
            DataKind::ThreadLocal => "tls",
        }
    }
    pub fn from_name(s: &str) -> Option<Self> {
        Some(match s {
            "rodata" => DataKind::ReadOnly,
            "data" => DataKind::Writable,
            "bss" => DataKind::Zeroed,
            "tls" => DataKind::ThreadLocal,
            _ => return None,
        })
    }
}

/// An absolute pointer-sized relocation inside a data object.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct DataReloc {
    pub offset: u32,
    pub target: Symbol,
    pub addend: i64,
}

#[derive(Clone, Debug)]
pub struct DataDecl {
    pub name: String,
    pub linkage: Linkage,
    pub kind: DataKind,
    pub align: u32,
    /// Initial contents (pointer slots covered by `relocs` should be zero).
    pub bytes: Vec<u8>,
    pub relocs: Vec<DataReloc>,
}

/// Declarations of everything a module can reference. Shared read-only by
/// all function compilations, so codegen can run on many threads at once.
#[derive(Clone, Debug, Default)]
pub struct ModuleDecls {
    pub funcs: Vec<FuncDecl>,
    pub datas: Vec<DataDecl>,
    func_names: FxHashMap<String, FuncId>,
    data_names: FxHashMap<String, DataId>,
}

impl ModuleDecls {
    /// Declares a function, or returns the existing declaration with this name.
    /// A definition linkage upgrades an existing `Import`.
    pub fn declare_func(&mut self, name: &str, sig: Signature, linkage: Linkage) -> FuncId {
        if let Some(&id) = self.func_names.get(name) {
            let d = &mut self.funcs[id.index()];
            if d.linkage == Linkage::Import && linkage != Linkage::Import {
                d.linkage = linkage;
                d.sig = sig;
            }
            return id;
        }
        let id = FuncId::new(self.funcs.len());
        self.funcs.push(FuncDecl {
            name: name.to_string(),
            sig,
            linkage,
            inline: InlineHint::None,
            cold: false,
            noreturn: false,
        });
        self.func_names.insert(name.to_string(), id);
        id
    }

    pub fn declare_data(&mut self, name: &str, linkage: Linkage, kind: DataKind) -> DataId {
        if let Some(&id) = self.data_names.get(name) {
            let d = &mut self.datas[id.index()];
            if d.linkage == Linkage::Import && linkage != Linkage::Import {
                d.linkage = linkage;
                d.kind = kind;
            }
            return id;
        }
        let id = DataId::new(self.datas.len());
        self.datas.push(DataDecl {
            name: name.to_string(),
            linkage,
            kind,
            align: 1,
            bytes: Vec::new(),
            relocs: Vec::new(),
        });
        self.data_names.insert(name.to_string(), id);
        id
    }

    /// Defines (or redefines) the contents of a data object.
    pub fn define_data(&mut self, id: DataId, align: u32, bytes: Vec<u8>, relocs: Vec<DataReloc>) {
        let d = &mut self.datas[id.index()];
        d.align = align.max(1);
        d.bytes = bytes;
        d.relocs = relocs;
    }

    pub fn func_by_name(&self, name: &str) -> Option<FuncId> {
        self.func_names.get(name).copied()
    }
    pub fn data_by_name(&self, name: &str) -> Option<DataId> {
        self.data_names.get(name).copied()
    }
    #[inline]
    pub fn func(&self, id: FuncId) -> &FuncDecl {
        &self.funcs[id.index()]
    }
    #[inline]
    pub fn data(&self, id: DataId) -> &DataDecl {
        &self.datas[id.index()]
    }
    pub fn symbol_name(&self, s: Symbol) -> &str {
        match s {
            Symbol::Func(f) => &self.funcs[f.index()].name,
            Symbol::Data(d) => &self.datas[d.index()].name,
        }
    }
    /// Anonymous private data object with a unique name.
    pub fn anon_data(&mut self, kind: DataKind, align: u32, bytes: Vec<u8>, relocs: Vec<DataReloc>) -> DataId {
        let name = format!("__forge_anon.{}", self.datas.len());
        let id = self.declare_data(&name, Linkage::Local, kind);
        self.define_data(id, align, bytes, relocs);
        id
    }
}

/// A compilation unit: declarations plus function bodies.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub decls: ModuleDecls,
    /// Indexed by `FuncId`; `None` for imports and not-yet-defined functions.
    pub bodies: Vec<Option<Function>>,
}

impl Module {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn declare_func(&mut self, name: &str, sig: Signature, linkage: Linkage) -> FuncId {
        let id = self.decls.declare_func(name, sig, linkage);
        if self.bodies.len() <= id.index() {
            self.bodies.resize_with(id.index() + 1, || None);
        }
        id
    }

    pub fn declare_data(&mut self, name: &str, linkage: Linkage, kind: DataKind) -> DataId {
        self.decls.declare_data(name, linkage, kind)
    }

    pub fn define_func(&mut self, id: FuncId, body: Function) {
        if self.bodies.len() <= id.index() {
            self.bodies.resize_with(id.index() + 1, || None);
        }
        self.bodies[id.index()] = Some(body);
    }

    pub fn body(&self, id: FuncId) -> Option<&Function> {
        self.bodies.get(id.index()).and_then(|b| b.as_ref())
    }

    /// Iterates defined functions.
    pub fn defined_funcs(&self) -> impl Iterator<Item = (FuncId, &Function)> {
        self.bodies.iter().enumerate().filter_map(|(i, b)| b.as_ref().map(|b| (FuncId::new(i), b)))
    }
}
