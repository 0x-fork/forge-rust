//! Target-independent optimization passes for Forge IR.
//!
//! STUB: the public API below is the contract used by `forge` and
//! `rustc_codegen_forge`; the passes are being implemented.

use forge_ir::{Function, Module, ModuleDecls};

/// Optimization level, mapped from rustc's `-Copt-level`.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default, Hash)]
pub enum OptLevel {
    /// No optimization: fastest compile (debug builds).
    #[default]
    O0,
    /// Cheap cleanups only.
    O1,
    /// Full pipeline (release default).
    O2,
    /// Full pipeline with more aggressive inlining/unrolling thresholds.
    O3,
}

/// Optimizes a whole module: interprocedural passes (inlining) plus the
/// per-function pipeline on every defined function (in parallel).
pub fn optimize_module(module: &mut Module, level: OptLevel) {
    let _ = (module, level);
}

/// Runs the per-function pipeline on one function.
pub fn optimize_function(func: &mut Function, decls: &ModuleDecls, level: OptLevel) {
    let _ = (func, decls, level);
}
