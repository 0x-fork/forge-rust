//! Forge facade: IR module in, object file out.
//!
//! STUB: API contract used by `rustc_codegen_forge`; being implemented.

pub use forge_ir as ir;
pub use forge_opt::OptLevel;

#[derive(Clone, Debug)]
pub struct CompileOptions {
    /// LLVM-style target triple, e.g. `aarch64-apple-darwin` or `arm64-apple-macosx11.0.0`.
    pub triple: String,
    pub opt_level: OptLevel,
    /// Run the IR verifier before and after optimization.
    pub verify: bool,
    /// Worker threads for per-function work (0 = available parallelism).
    pub threads: usize,
    /// Put each function in its own section (enables dead-stripping).
    pub function_sections: bool,
}

#[derive(Debug)]
pub struct Error(pub String);

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Error {}

/// Optimizes and compiles `module`, returning the bytes of a relocatable
/// object file for `opts.triple`.
pub fn compile_module(module: ir::Module, opts: &CompileOptions) -> Result<Vec<u8>, Error> {
    let _ = (module, opts);
    Err(Error("forge::compile_module: not implemented yet".into()))
}
