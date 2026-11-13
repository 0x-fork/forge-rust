# Forge architecture

Forge is a compiler backend for Rust only. It plugs into `rustc` as a codegen
backend (`-Zcodegen-backend`), replacing LLVM. It is not a general LLVM clone:
the IR, passes and code generator only cover what Rust MIR needs, which keeps
every layer small and fast.

```
 rustc (parse, typeck, borrowck, MIR opts, monomorphization)
   │  MIR per mono item, CGU partitioning
   ▼
 rustc_codegen_forge        MIR → Forge IR         (rustc main thread, per CGU)
   │  forge_ir::Module (Send)
   ▼
 forge::compile_module      per CGU, on rustc_codegen_ssa worker threads
   ├─ forge-opt             inlining + scalar/memory/loop passes (OptLevel)
   ├─ forge-codegen         target-independent machine layer: TargetIsa trait,
   │                        i128 legalization, register allocator, parallel moves
   ├─ forge-aarch64         isel, AAPCS64/Darwin ABI, frame layout, encoder
   └─ forge-object          object writer (Mach-O today)
   ▼
 .o files → rustc's normal linker invocation
```

## Crates

| crate | role |
|---|---|
| `forge-ir` | SSA IR with block parameters. Flat `Vec` storage and `u32` handles; `InstData` is 32 bytes. Builder with on-the-fly SSA construction (Braun et al.), text format + parser, verifier, CFG/dominator/loop analyses. |
| `forge-opt` | Optimizer. `optimize_module(&mut Module, OptLevel)`. |
| `forge-interp` | Reference interpreter for differential testing of passes. |
| `forge-codegen` | ISA-independent backend layer: `TargetIsa`, target triple lookup, legalization, register allocation. |
| `forge-aarch64` | AArch64 backend (Apple arm64 ABI). |
| `forge-object` | Object file emission behind a format-agnostic interface. |
| `forge` | Facade: verify → optimize → parallel codegen → object bytes. |
| `forge-tool` | `forge` CLI: compile/disasm/bench IR text files (like `llc`). |
| `rustc_codegen_forge` | The rustc plugin. |

## Design choices that make it fast

* **Rust-only IR.** No generic metadata, no debug intrinsics, no exception
  edges, no vector types we don't use. Every instruction is a fixed-size enum;
  operands that vary in count live in one shared pool.
* **Rely on rustc's MIR optimizer.** rustc already inlines, does GVN and SROA
  at the MIR level. Forge's passes target what MIR can't do: lower-level
  CSE/GVN on address arithmetic, cross-function inlining after
  monomorphization, mem2reg after inlining, LICM, bounds-check elimination.
* **SSA from the start.** The frontend keeps non-address-taken scalar and
  scalar-pair locals in SSA variables, so most code never touches memory.
* **Parallelism.** Each CGU is lowered on rustc's thread and compiled on a
  worker; functions inside a module are independent (`ModuleDecls` is shared
  read-only) so the backend can also fan out per function.
* **Direct encoding.** Instruction selection emits machine instructions that are
  encoded straight to bytes; no assembler, no textual round-trips.

## Modularity for more targets

Adding a target = a new `forge-<isa>` crate implementing `TargetIsa` (isel,
ABI, encoding) and, if the object format is new, an implementation in
`forge-object` (ELF/COFF). The IR, optimizer, register allocator and the rustc
frontend are target-independent; the frontend only asks rustc's `FnAbi` how
values are passed and maps it onto IR signatures.

## Current limitations

* Unwinding: panics abort (build with `-Cpanic=abort`). Cleanup blocks are not
  emitted.
* SIMD: `simd_*` intrinsics are emulated lane by lane; only 64-bit vectors can
  cross call boundaries until the IR gets a 128-bit vector type.
* No inline assembly, no `global_asm!`, no f16/f128, no debug info, no LTO.
