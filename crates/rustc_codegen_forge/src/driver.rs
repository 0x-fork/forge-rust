//! Glue between `rustc_codegen_ssa`'s CGU scheduler and Forge.
//!
//! `compile_codegen_unit` runs on rustc's main thread: it lowers every mono
//! item of the CGU from MIR to Forge IR (needs `TyCtxt`). `codegen` then runs
//! on a worker thread: Forge optimizes and compiles the IR module to an object
//! file. CGUs are pipelined, so lowering of CGU N+1 overlaps with machine code
//! generation of CGU N.

use std::convert::Infallible;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use rustc_ast::expand::allocator::AllocatorMethod;
use rustc_attr_ir::Linkage as RLinkage;
use rustc_codegen_ssa::back::lto::ThinModule;
use rustc_codegen_ssa::back::write::{
    CodegenContext, FatLtoInput, ModuleConfig, SharedEmitter, TargetMachineFactoryFn, ThinLtoInput,
};
use rustc_codegen_ssa::traits::{ExtraBackendMethods, WriteBackendMethods};
use rustc_codegen_ssa::{CompiledModule, ModuleCodegen, ModuleKind};
use rustc_data_structures::profiling::SelfProfilerRef;
use rustc_errors::DiagCtxt;
use rustc_middle::dep_graph::WorkProduct;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mono::{MonoItem, Visibility};
use rustc_middle::ty::TyCtxt;
use rustc_session::config::{OptLevel, OutputType};
use rustc_session::{BorrowedIncrCompSession, Session};
use rustc_span::Symbol;

use crate::base::ModuleCx;

/// A lowered CGU waiting for machine code generation.
pub(crate) struct ForgeModule {
    module: crate::backend::ir::Module,
    opts: crate::backend::CompileOptions,
    dump_ir: bool,
}

fn opt_level(tcx: TyCtxt<'_>) -> crate::backend::OptLevel {
    if let Ok(v) = std::env::var("FORGE_OPT") {
        return match v.as_str() {
            "0" => crate::backend::OptLevel::O0,
            "1" => crate::backend::OptLevel::O1,
            "2" => crate::backend::OptLevel::O2,
            _ => crate::backend::OptLevel::O3,
        };
    }
    match tcx.sess.opts.optimize {
        OptLevel::No => crate::backend::OptLevel::O0,
        OptLevel::Less => crate::backend::OptLevel::O1,
        OptLevel::More | OptLevel::Size | OptLevel::SizeMin => crate::backend::OptLevel::O2,
        OptLevel::Aggressive => crate::backend::OptLevel::O3,
    }
}

fn compile_options(tcx: TyCtxt<'_>) -> crate::backend::CompileOptions {
    crate::backend::CompileOptions {
        triple: rustc_codegen_ssa::back::versioned_llvm_target(tcx.sess).into_owned(),
        opt_level: opt_level(tcx),
        verify: cfg!(debug_assertions) || crate::env_flag("FORGE_VERIFY"),
        // rustc already runs one worker per CGU; keep per-module work on this thread.
        threads: 1,
        function_sections: tcx.sess.opts.unstable_opts.function_sections.unwrap_or(tcx.sess.target.function_sections),
    }
}

pub(crate) fn linkage_for(linkage: RLinkage, visibility: Visibility, is_compiler_builtins: bool) -> crate::backend::ir::Linkage {
    use crate::backend::ir::Linkage;
    match (linkage, visibility) {
        (RLinkage::External, Visibility::Default) if is_compiler_builtins => Linkage::Hidden,
        (RLinkage::External, Visibility::Default | Visibility::Protected) => Linkage::Export,
        (RLinkage::External, Visibility::Hidden) => Linkage::Hidden,
        (RLinkage::Internal, _) => Linkage::Local,
        (RLinkage::WeakAny | RLinkage::WeakODR | RLinkage::LinkOnceAny | RLinkage::LinkOnceODR, Visibility::Hidden) => {
            Linkage::Hidden
        }
        (RLinkage::WeakAny | RLinkage::WeakODR | RLinkage::LinkOnceAny | RLinkage::LinkOnceODR, _) => Linkage::Weak,
        (l, v) => panic!("unsupported linkage {l:?} / visibility {v:?}"),
    }
}

fn codegen_cgu(tcx: TyCtxt<'_>, cgu_name: Symbol) -> ForgeModule {
    let cgu = tcx.codegen_unit(cgu_name);
    let mono_items = cgu.items_in_deterministic_order(tcx);
    let mut mcx = ModuleCx::new(tcx);
    let is_compiler_builtins = tcx.is_compiler_builtins(rustc_hir::def_id::LOCAL_CRATE);

    // Declare all functions of this CGU with their final linkage first so
    // calls between them are direct and local.
    for &(item, data) in &mono_items {
        if let MonoItem::Fn(instance) = item {
            if tcx.codegen_instance_attrs(instance.def).flags.contains(CodegenFnAttrFlags::NAKED) {
                tcx.dcx().fatal("naked functions are not supported by rustc_codegen_forge yet");
            }
            let linkage = linkage_for(data.linkage, data.visibility, is_compiler_builtins);
            mcx.declare_instance(instance, linkage);
        }
    }

    for (item, _data) in mono_items {
        match item {
            MonoItem::Fn(instance) => crate::base::codegen_fn(&mut mcx, instance),
            MonoItem::Static(def_id) => crate::constant::codegen_static(&mut mcx, def_id),
            MonoItem::GlobalAsm(_) => {
                tcx.dcx().fatal("global_asm! is not supported by rustc_codegen_forge yet")
            }
        }
    }
    crate::shims::maybe_create_entry_wrapper(&mut mcx, cgu.is_primary());
    mcx.finalize_constants();

    ForgeModule {
        module: mcx.module,
        opts: compile_options(tcx),
        dump_ir: crate::env_flag("FORGE_DUMP_MODULE"),
    }
}

fn emit_module(
    output_filenames: &rustc_session::config::OutputFilenames,
    prof: &SelfProfilerRef,
    module: ForgeModule,
    kind: ModuleKind,
    name: String,
) -> Result<CompiledModule, String> {
    let t0 = Instant::now();
    if module.dump_ir {
        eprintln!("; ===== module {name} =====\n{}", module.module);
    }
    let n_funcs = module.module.defined_funcs().count();
    let bytes = prof
        .generic_activity_with_arg("forge compile module", &*name)
        .run(|| crate::backend::compile_module(module.module, &module.opts))
        .map_err(|e| format!("forge failed to compile {name}: {e}"))?;
    let tmp_file = output_filenames.temp_path_for_cgu(OutputType::Object, &name);
    std::fs::write(&tmp_file, &bytes).map_err(|e| format!("error writing object file: {e}"))?;
    if crate::env_flag("FORGE_TIME") {
        eprintln!("[forge] cgu {name}: {n_funcs} fns, {} bytes, backend {:?}", bytes.len(), t0.elapsed());
    }
    Ok(CompiledModule {
        name,
        kind,
        object: Some(tmp_file),
        global_asm_object: None,
        dwarf_object: None,
        bytecode: None,
        assembly: None,
        llvm_ir: None,
    })
}

#[derive(Copy, Clone)]
pub(crate) struct ForgeDriver;

impl ExtraBackendMethods for ForgeDriver {
    type Module = ForgeModule;

    fn codegen_allocator<'tcx>(&self, tcx: TyCtxt<'tcx>, _module_name: &str, methods: &[AllocatorMethod]) -> ForgeModule {
        let mut mcx = ModuleCx::new(tcx);
        crate::shims::codegen_allocator(&mut mcx, methods);
        ForgeModule { module: mcx.module, opts: compile_options(tcx), dump_ir: crate::env_flag("FORGE_DUMP_MODULE") }
    }

    fn compile_codegen_unit(
        &self,
        tcx: TyCtxt<'_>,
        cgu_name: Symbol,
        _bitcode_needed: bool,
    ) -> (ModuleCodegen<ForgeModule>, u64) {
        let start_time = Instant::now();
        let dep_node = tcx.codegen_unit(cgu_name).codegen_dep_node(tcx);
        let (module, _) = tcx.dep_graph.with_task(
            dep_node,
            tcx,
            || {
                let m = codegen_cgu(tcx, cgu_name);
                ModuleCodegen::new_regular(cgu_name.as_str().to_owned(), m)
            },
            Some(rustc_middle::dep_graph::hash_result),
        );
        let elapsed = start_time.elapsed();
        if crate::env_flag("FORGE_TIME") {
            eprintln!("[forge] cgu {cgu_name}: MIR->IR {elapsed:?}");
        }
        (module, elapsed.as_nanos() as u64)
    }
}

impl WriteBackendMethods for ForgeDriver {
    type Module = ForgeModule;
    type ModuleBuffer = Infallible;
    type TargetMachine = ();
    type ThinData = Infallible;

    fn target_machine_factory(&self, _sess: &Session) -> TargetMachineFactoryFn<Self> {
        Arc::new(|_, _| ())
    }

    fn optimize_and_codegen_fat_lto(
        _sess: &Session,
        _cgcx: &CodegenContext,
        _shared_emitter: &SharedEmitter,
        _tm_factory: TargetMachineFactoryFn<Self>,
        _exported_symbols_for_lto: &[String],
        _each_linked_rlib_for_lto: &[PathBuf],
        _modules: Vec<FatLtoInput<Self>>,
    ) -> CompiledModule {
        unreachable!()
    }

    fn run_thin_lto(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _incr_comp_session: Option<&BorrowedIncrCompSession>,
        _dcx: rustc_errors::DiagCtxtHandle<'_>,
        _exported_symbols_for_lto: &[String],
        _each_linked_rlib_for_lto: &[PathBuf],
        _modules: Vec<ThinLtoInput<Self>>,
    ) -> (Vec<ThinModule<Self>>, Vec<WorkProduct>) {
        unreachable!()
    }

    fn optimize(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _shared_emitter: &SharedEmitter,
        _module: &mut ModuleCodegen<Self::Module>,
        _config: &ModuleConfig,
    ) {
    }

    fn optimize_and_codegen_thin(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _shared_emitter: &SharedEmitter,
        _tm_factory: TargetMachineFactoryFn<Self>,
        _thin: ThinModule<Self>,
    ) -> CompiledModule {
        unreachable!()
    }

    fn codegen(
        cgcx: &CodegenContext,
        prof: &SelfProfilerRef,
        shared_emitter: &SharedEmitter,
        module: ModuleCodegen<Self::Module>,
        _config: &ModuleConfig,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        emit_module(&cgcx.output_filenames, prof, module.module_llvm, module.kind, module.name)
            .unwrap_or_else(|err| dcx.handle().fatal(err))
    }

    fn serialize_module(_module: Self::Module, _is_thin: bool) -> Self::ModuleBuffer {
        unreachable!()
    }
}
