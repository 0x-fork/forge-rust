//! Whole-program mode (`FORGE_LTO=1`; `forge` sets `FORGE_LTO=auto` for
//! release profiles), Forge's equivalent of fat LTO.
//!
//! * A library (`rlib`) writes its crate module next to the rlib
//!   (`lib<name>.forge-lto`), with the names of the functions only Rust code
//!   can reference: the module as it is between the optimizer's two phases
//!   (inlined into, through the early pipeline, each body marked
//!   `pre_opt`), so that the executable does not redo that work. With
//!   `FORGE_LTO_RAW=1`, the module before the optimizer ran.
//! * An executable loads the modules of all its Rust dependencies, links
//!   them with its own into one module, makes local every function that
//!   only Rust code references (not the entry point, `#[no_mangle]`, std's
//!   internal symbols, what assembly names), then optimizes and compiles
//!   that module with Forge's per-function parallelism. Its own code
//!   inlines the libraries' functions; a library's body only takes a callee
//!   that became local with one call site; constant propagation,
//!   dead-function removal and identical-code folding cross crates. The
//!   dependencies' own objects stay in their rlibs: the linker only loads
//!   an archive member for an undefined symbol, and the module defines
//!   everything they did.
//!
//! Crates without such a file (the prebuilt std, LLVM-compiled crates) are
//! boundaries. A boundary that is not from the sysroot could reference a
//! dependency's function the module made local, and pull that dependency's
//! object in next to the module's copy: the executable is then built
//! without the whole-program step.

use std::path::{Path, PathBuf};

use rustc_hir::def_id::LOCAL_CRATE;
use rustc_middle::ty::TyCtxt;
use rustc_structures::CrateType;

use crate::backend::ir;

const MAGIC: &str = "forge-lto 2";

/// What the whole-program mode asks of a module.
#[derive(Clone, Debug, Default)]
pub(crate) enum Role {
    #[default]
    None,
    /// Write the crate module to this path.
    Write(PathBuf),
    /// Link the modules at these paths into the crate module.
    Link(Vec<PathBuf>),
}

pub(crate) fn enabled() -> bool {
    crate::env_flag("FORGE_LTO")
}

/// `FORGE_LTO=auto`, what `forge` sets for a release build whose profile
/// does not ask for LTO: the mode is on for executables, not for test
/// harnesses (a package can have dozens, each one the whole program
/// again), and an executable that cannot use it is built without a word.
/// Only for the targets where the mode is measured and tested
/// ([`auto_target`]); elsewhere `FORGE_LTO=1` asks for it.
pub(crate) fn auto() -> bool {
    std::env::var("FORGE_LTO").is_ok_and(|v| v == "auto")
}

/// The targets `FORGE_LTO=auto` applies to: Darwin, and aarch64 and x86_64
/// Linux with glibc (ELF needs nothing of its own: an internalized function
/// is a local symbol, the dependencies' objects stay in their rlibs as
/// unloaded archive members, and the module's one object carries its own
/// `.eh_frame` and `.gcc_except_table`). Not Windows (experimental).
fn auto_target(target: &rustc_target::spec::Target) -> bool {
    use rustc_target::spec::{Arch, Env, Os};
    target.is_like_darwin
        || (matches!(target.os, Os::Linux) && matches!(target.env, Env::Gnu) && matches!(target.arch, Arch::AArch64 | Arch::X86_64))
}

fn sidecar(rlib: &Path) -> PathBuf {
    rlib.with_extension("forge-lto")
}

/// The role of this crate's (whole-crate) module.
pub(crate) fn role(tcx: TyCtxt<'_>) -> Role {
    let types = tcx.crate_types();
    if types == [CrateType::Rlib] {
        let name = tcx.crate_name(LOCAL_CRATE);
        // A module left by an earlier build must not outlive this rlib.
        if let rustc_session::config::OutFileName::Real(p) =
            rustc_session::output::filename_for_input(tcx.sess, CrateType::Rlib, name, tcx.output_filenames(()))
        {
            let _ = std::fs::remove_file(sidecar(&p));
        }
    }
    if !enabled() || tcx.sess.opts.optimize == rustc_session::config::OptLevel::No || tcx.sess.opts.incremental.is_some() {
        return Role::None;
    }
    if auto() && !auto_target(&tcx.sess.target) {
        return Role::None;
    }
    if types == [CrateType::Rlib] {
        if tcx.is_compiler_builtins(LOCAL_CRATE) || rustc_attr_ir::find_attr!(tcx, crate, NoBuiltins) {
            return Role::None;
        }
        let name = tcx.crate_name(LOCAL_CRATE);
        let out = rustc_session::output::filename_for_input(tcx.sess, CrateType::Rlib, name, tcx.output_filenames(()));
        return match out {
            rustc_session::config::OutFileName::Real(p) => Role::Write(sidecar(&p)),
            _ => Role::None,
        };
    }
    if types != [CrateType::Executable] || (auto() && tcx.sess.opts.test) {
        return Role::None;
    }
    use rustc_middle::middle::dependency_format::Linkage;
    let formats = tcx.dependency_formats(());
    let Some(list) = formats.get(&CrateType::Executable) else { return Role::None };
    let mut deps = Vec::new();
    for &cnum in tcx.crates(()) {
        match list.get(cnum) {
            Some(Linkage::Static) => {}
            Some(Linkage::NotLinked) | None => continue,
            Some(_) => return note(tcx, "a dependency is linked dynamically"),
        }
        let src = tcx.used_crate_source(cnum);
        let Some(rlib) = src.rlib.as_ref() else { continue };
        let ir = sidecar(rlib);
        if ir.is_file() {
            deps.push(ir);
        } else if !(rlib.to_string_lossy().contains("/lib/rustlib/") || tcx.is_compiler_builtins(cnum)) {
            return note(tcx, &format!("crate `{}` has no Forge IR", tcx.crate_name(cnum)));
        }
    }
    deps.sort();
    if deps.is_empty() { Role::None } else { Role::Link(deps) }
}

fn note(tcx: TyCtxt<'_>, why: &str) -> Role {
    if auto() {
        return Role::None;
    }
    tcx.sess.dcx().warn(format!("FORGE_LTO: {why}: building without the whole-program step"));
    Role::None
}

/// Writes `module` (with the names of the functions only Rust code
/// references, and the ones assembly names) to `path`.
pub(crate) fn write(path: &Path, module: &ir::Module, private: &[String], asm_syms: &[String], level: u8) -> Result<(), String> {
    let text = ir::print::module_to_string(module);
    let mut out = String::with_capacity(text.len() + 64 * private.len() + 64);
    out.push_str(&format!("{MAGIC} {} {} {level}\n", private.len(), asm_syms.len()));
    for n in private.iter().chain(asm_syms) {
        out.push_str(n);
        out.push('\n');
    }
    out.push_str(&text);
    // Written whole, then renamed: a reader never sees half a module.
    let tmp = path.with_extension("forge-lto.tmp");
    std::fs::write(&tmp, out).map_err(|e| format!("cannot write {}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, path).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

pub(crate) struct Loaded {
    pub module: ir::Module,
    pub private: Vec<String>,
    pub asm_syms: Vec<String>,
    /// The crate's optimization level (1 to 3).
    pub level: u8,
}

fn read(path: &Path) -> Result<Loaded, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let bad = || format!("{}: not a Forge LTO module", path.display());
    let (header, mut rest) = text.split_once('\n').ok_or_else(bad)?;
    let counts = header.strip_prefix(MAGIC).ok_or_else(bad)?;
    let counts: Vec<usize> = counts.split_whitespace().map(|c| c.parse().map_err(|_| bad())).collect::<Result<_, _>>()?;
    let [np, na, level] = counts[..] else { return Err(bad()) };
    let mut names = Vec::with_capacity(np + na);
    for _ in 0..np + na {
        let (n, r) = rest.split_once('\n').ok_or_else(bad)?;
        names.push(n.to_string());
        rest = r;
    }
    let asm_syms = names.split_off(np);
    let module = ir::parse::parse_module(rest).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(Loaded { module, private: names, asm_syms, level: level as u8 })
}

/// Reads the modules at `paths`, in parallel.
pub(crate) fn read_all(paths: &[PathBuf]) -> Result<Vec<Loaded>, String> {
    std::thread::scope(|s| {
        let handles: Vec<_> = paths.iter().map(|p| s.spawn(move || read(p))).collect();
        handles.into_iter().map(|h| h.join().unwrap_or_else(|_| Err("reading a Forge LTO module panicked".into()))).collect()
    })
}

type Pending = (Vec<PathBuf>, std::thread::JoinHandle<Result<Vec<Loaded>, String>>);
static PREFETCH: std::sync::Mutex<Option<Pending>> = std::sync::Mutex::new(None);

/// Starts reading the modules at `paths` on another thread, while rustc
/// collects and lowers the executable's own code (on synbench, that hides
/// the 105 ms of reading behind the 110 ms of mono item collection).
pub(crate) fn prefetch(paths: &[PathBuf]) {
    let owned = paths.to_vec();
    let handle = std::thread::spawn(move || read_all(&owned));
    *PREFETCH.lock().unwrap() = Some((paths.to_vec(), handle));
}

/// The modules at `paths`: the prefetched ones when they are the same
/// files, else read now.
pub(crate) fn take_or_read(paths: &[PathBuf]) -> Result<Vec<Loaded>, String> {
    let pending = PREFETCH.lock().unwrap().take();
    if let Some((p, h)) = pending {
        if p == paths {
            return h.join().unwrap_or_else(|_| Err("reading a Forge LTO module panicked".into()));
        }
    }
    read_all(paths)
}
