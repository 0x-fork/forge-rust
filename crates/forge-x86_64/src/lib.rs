//! # forge-x86_64
//!
//! The x86-64 backend of Forge (System V ABI: macOS, Linux).
//!
//! Pipeline per function, the same as the AArch64 backend: (i128
//! legalization) -> instruction selection ([`lower`]) -> register
//! allocation (`forge_codegen::regalloc`) -> frame layout and encoding
//! ([`emit`]). See `README.md`.

pub mod abi;
pub mod emit;
pub mod encode;
pub mod inst;
pub mod lower;
pub mod regs;

use forge_codegen::{CodegenContext, CodegenError, CompiledFunction, RegEnv, TargetIsa, Triple};
use forge_ir::{Function, ModuleDecls};

/// The x86-64 ISA.
pub struct X64Isa {
    triple: Triple,
    env: RegEnv,
    darwin: bool,
}

#[derive(Default)]
struct Scratch {
    lower: lower::LowerCtx,
    emit: emit::EmitCtx,
}

impl X64Isa {
    pub fn new(triple: Triple) -> Self {
        let darwin = triple.is_darwin();
        X64Isa { triple, env: regs::reg_env(), darwin }
    }
}

impl TargetIsa for X64Isa {
    fn name(&self) -> &'static str {
        "x86_64"
    }
    fn triple(&self) -> &Triple {
        &self.triple
    }
    fn compile_function(
        &self,
        decls: &ModuleDecls,
        func: &Function,
        ctx: &mut CodegenContext,
    ) -> Result<CompiledFunction, CodegenError> {
        let legal = forge_codegen::legalize::legalize_i128(func, decls, &mut ctx.legalize)?;
        let func = legal.as_ref().unwrap_or(func);
        let mut s = ctx.take_isa_scratch::<Scratch>();
        let r = (|| {
            let mut l = lower::Lower { f: func, decls, c: &mut s.lower, darwin: self.darwin, cur_block: 0 };
            l.run()?;
            emit::finish(&mut s.lower, &mut s.emit, &self.env, func, self.darwin)
        })();
        ctx.put_isa_scratch(s);
        r.map_err(|e| match e {
            CodegenError::Invalid(m) => CodegenError::Invalid(format!("{}: {m}", func.name)),
            CodegenError::Unsupported(m) => CodegenError::Unsupported(format!("{}: {m}", func.name)),
            CodegenError::RegAlloc(m) => CodegenError::RegAlloc(format!("{}: {m}", func.name)),
            CodegenError::Abi(m) => CodegenError::Abi(format!("{}: {m}", func.name)),
        })
    }
}

/// Creates the x86-64 ISA for `triple`.
pub fn isa(triple: Triple) -> Box<dyn TargetIsa> {
    Box::new(X64Isa::new(triple))
}

/// `FORGE_NO_TAIL_CALLS=1` keeps calls in tail position as `call` + `ret`.
pub(crate) fn no_tail_calls() -> bool {
    static V: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var("FORGE_NO_TAIL_CALLS").is_ok_and(|v| v != "0"))
}
