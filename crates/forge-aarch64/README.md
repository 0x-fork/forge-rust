# forge-aarch64

AArch64 backend of Forge (Apple arm64 / DarwinPCS; AAPCS64 differences are
isolated in `abi.rs`). Input: one Forge IR function; output: machine code +
symbolic relocations + compact-unwind encoding (`forge_codegen::CompiledFunction`).

## Pipeline (per function, one thread, all buffers reused)

```
IR Function
  │  forge_codegen::legalize::legalize_i128   (only if the function uses i128)
  ▼
lower.rs + lower/ops.rs    instruction selection → MInst with virtual registers
  │  machine DCE (emit.rs)
  ▼
forge_codegen::regalloc     linear scan with splitting (Wimmer-style)
  ▼
emit.rs                     frame layout, prologue/epilogue, edits (moves),
                            encoding (encode.rs), branch fixups, jump tables
```

### Instruction selection (`lower.rs`, `lower/ops.rs`)

* Blocks are lowered **backwards** (terminator first). A user can fold the
  definition of an operand into itself if it is in the same block, has a
  single use and is pure (loads: no intervening store/call — "side-effect
  colors"). Each IR instruction's code is produced forward into a chunk; the
  chunks are reversed at the end of the block.
* Use counts are kept exact: every IR operand reference becomes exactly one
  of `reg(v)`, `ext32/ext64(v)` or an absorbed immediate (`consume(v)`).
  Definitions whose results end up unused are skipped.
* Fusions: `icmp`/`fcmp` + `brif` → `cmp` + `b.cond`; compares with 0 →
  `cbz/cbnz`; single-bit tests and sign tests → `tbz/tbnz`; overflow flag +
  `brif` → `adds/subs` + `b.vs/b.hs/b.lo`; compare + `select` → `csel/fcsel`,
  `cset`, `csetm`; add/sub/cmp 12-bit (shifted) immediates (negated when
  needed); logical immediates; shifted-register and extended-register
  operands; `madd/msub`; `bic/orn/eon`; addressing modes `[x, #imm]`
  (scaled/unscaled/large), `[x, x, lsl #n]` (also when the shift is shared),
  `[x, w, sxtw|uxtw]`, stack slots `[sp, #off]`; extending loads
  (`ldrsb`, `ldrh`, ...); `mul` by power of two → `lsl`.
* Constants: `movz/movn/movk` minimal sequences or `orr #bitmask`; floats via
  `movi d, #0`, `fmov #imm8` or a GPR. Single-instruction constants are
  rematerialized at each use **in their defining block**; uses in other blocks
  share the definition (so constants hoisted out of loops stay hoisted).
* Switch: dense (≥4 cases, range ≤ 3·cases) → bounds check + inline relative
  jump table (`adr/ldrsw/add/br`); otherwise a binary/linear compare tree.
* Critical edges and edges with block arguments out of multi-successor
  blocks get **edge blocks**; empty ones are threaded away at emission.
* Loop rotation by placement: a small loop-header test block is placed after
  its last latch, so loops run one taken branch per iteration.
* Constants inside loops are hoisted to the outermost loop's preheader
  (immediate dominator of the header); forge-opt's LICM deliberately leaves
  constants in place for the backend.
* Single-use pure computations feeding only a `jump`'s block arguments are
  sunk to the jump (so `i + 1` and `i` can share a register).
* Machine DCE removes constant materializations whose uses all folded into
  immediates in later blocks.
* MemOp: inline `ldp/stp` + overlapping tail for constant lengths ≤ 128
  (memcpy/memset) or ≤ 16 (memmove); otherwise calls `memcpy/memmove/memset`.
* Atomics (LSE): `ldadd/ldclr/ldeor/ldset/ldsmax/ldsmin/ldumax/ldumin/swp`
  with `a/l/al` suffixes, `cas` via x16, `nand` via a CAS loop, `ldar/stlr`,
  `dmb ish` / `dmb ishld`.
* `v128` (opaque 128-bit SIMD values, class `RegClass::Vector`): only moved.
  `load.v128`/`store` → `ldr/str q` with every address mode (`[x, #imm]`
  scaled by 16, `ldur/stur q` for other offsets in ±256, x17 otherwise;
  `[x, x, lsl #4]`, `[x, w, sxtw]`, stack slots); copies → `mov vd.16b,
  vn.16b`. `bitcast` v128↔i128 arrives from the i128 legalizer as a
  two-result `bitcast.i64` (→ `fmov x_lo, d` + `mov x_hi, v.d[1]`, each only
  if used) and a `bor` with a v128 result (→ `fmov d, x_lo` + `mov v.d[1],
  x_hi`, `xzr` for zero halves); see `forge_codegen::legalize`.

### Narrow-integer invariant

`i8`/`i16`/`i32` values live in 64-bit registers whose bits above the type
width are **undefined**. Operations whose result depends on those bits
extend explicitly: compares (first operand extended, second via the
extended-register `cmp` form), division/remainder, right shifts and rotates,
`clz/ctz/popcnt/bitrev/bswap`, min/max, int→float, `uext/sext`, switch
selectors, narrow overflow ops, call arguments / returns with `ArgExt`
(Darwin: extended to 32 bits by the caller). `trunc` is free (register
alias). Values known to be zero-extended (narrow loads, compare results,
`uext`, masked `and`, constants, atomics) skip the extension. 32-bit
operations use W registers.

### ABI (`abi.rs`, Apple arm64)

x0–x7 / v0–v7 for arguments and results, `sret` in x8, stack arguments packed
at natural size/alignment (Darwin), C-variadic arguments in 8-byte stack
slots, i128 in two consecutive GPRs (Darwin does not align to an even
register) or a 16-byte stack slot. v128 (`uint8x16_t`, `Simd<u8, 16>`) takes
the next vector register (one q register; the v0–v7 counter is shared with
f32/f64) or, once v0–v7 are used up, a 16-byte aligned 16-byte stack slot
(both ABIs; matches clang); it is returned in the next vector register.
Variadic v128 arguments are rejected. Multiple return values use x0–x7 /
v0–v7 in order; more is an error.

### Register allocation

`forge_codegen::regalloc` (shared by future ISAs): linear scan over live
ranges with holes, SSA path-exploration liveness, splitting/spilling with
next-use heuristics (spill right after the last use before the conflict),
spill store once at the definition, constants rematerialized instead of
spilled, move hints (also through block parameters and ABI registers),
data-flow resolution of edges with parallel-move sequentialization. Allocatable: x0–x15, x19–x28
(caller-saved first, so leaf functions never touch callee-saved registers),
v0–v31 (v8–v15 callee-saved, low 64 bits). Never allocated: **x16/x17**
(emission scratch: parallel-move cycles, stack-to-stack moves, large offsets,
CAS/memcpy expansions; linker veneers clobber them too), **x18** (Apple
platform register), x29 (fp), x30 (lr), sp.

Register classes: `Int` (x registers), `Float` (f32/f64) and `Vector`
(v128). `Float` and `Vector` form one bank (v0–v31) and are allocated
together; every allocator edit carries the class of the moved value, so
vector moves copy all 128 bits (`mov v.16b`, `ldr/str q`). Calls preserve
only the low 64 bits of v8–v15 (`RegEnv::partially_saved`): for `Vector`
values those registers count as clobbered by every call, so a v128 live
across a call is spilled (or kept in its slot) and reloaded, while f32/f64
values keep using v8–v15 across calls. The prologue/epilogue still save only
d8–d15 (low halves), which is all the ABI requires of the callee. Parallel-move
cycles of 64-bit values go through x16; 128-bit cycles go through a
dedicated 16-byte spill slot (allocated only in functions that need it).

### Frame layout (`emit.rs`)

```
  incoming stack args   fp + 16 + off
  saved lr / fp         fp + 8 / fp          (frame-pointer chain always kept)
  callee-saved pairs    fp-16: x19/x20, then x21/x22, ..., d8/d9, ...
  IR stack slots
  spill slots           8-byte units from a 16-byte aligned base; v128
                        slots are 16 B at 16-byte aligned (even) units,
                        the alignment hole is reused by the next 8 B slot
  outgoing args         sp
```

Prologue `stp ..., [sp, #-N]!; stp ...; stp x29, x30, [sp, #cs]; add x29, sp,
#cs; sub sp, sp, #locals`; frames > 4 KiB are probed page by page; slots with
alignment > 16 realign `sp`. Leaf functions without stack use get no frame.
Compact unwind: `UNWIND_ARM64_MODE_FRAME` with the saved pairs, or
`MODE_FRAMELESS` (stack size 0).

### Emission

Edits from the allocator (moves, spills, reloads, constant
rematerializations) are emitted at their gaps. A per-block copy tracker
drops moves whose destination already holds the source value (e.g.
`mov x19, x0 ... mov x0, x19`);
the zero-move edge blocks are skipped and branches retargeted. Branches are
emitted short; if any is out of range (functions > 1 MiB, or `tbz` > 32 KiB),
the function is re-emitted with long forms (inverted branch over `b`).
Relocations: `BRANCH26` for calls, `PAGE21/PAGEOFF12` (+ addend) for local
symbols, `GOT_LOAD_*` for imported and weak symbols, `TLVP_LOAD_*` + call
through the descriptor for thread-locals.

## Unsupported / known gaps

* i128: multiply-with-overflow, `smulhi/umulhi`, atomics and variadic i128
  arguments are rejected with `CodegenError::Unsupported`.
* Atomic operations on floats and v128; `select`/arithmetic/compares on
  v128 (the IR verifier rejects them anyway); variadic v128 arguments.
* A 128-bit parallel-move cycle costs a `str q`/`ldr q` pair through the
  stack (no free-register or `eor`-swap cycle breaking).
* Spill slots beyond ~32 KiB of spill area (error), no spill-slot sharing.
* No `ldp/stp` merging of ordinary loads/stores, no `adrp+ldr` folding of
  global loads.
* Very large functions with huge liveness (hundreds of values live across
  thousands of blocks) compile at ~0.6-1M IR insts/s instead of ~3M.
* Stack probes are emitted inline (not `__chkstk`-style calls).

## Tests

* `tests/encoding.rs`: ~200 instruction forms checked bit-for-bit against the
  system assembler (`cc -c -x assembler`), all logical immediates round-tripped.
* End-to-end tests live in `crates/forge/tests/` (IR → object → linked with a
  C/C++ driver → run); `e2e_v128.rs` covers v128 against clang's
  `uint8x16_t`/`__int128`.
* `forge-codegen`'s `regalloc::tests::random_vector_programs` checks the
  allocator on random programs mixing 64-bit floats and 128-bit vectors
  (calls clobber the high halves of partially saved registers).
