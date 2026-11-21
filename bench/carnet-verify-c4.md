# Cycle 4 Carnet verification

## Quiet-PC cold builds

The native Windows x64 GNU PC used the pinned 13 November nightly, 12 Cargo jobs, a pre-fetched private Cargo home shared by both compilers, and `--locked --offline`. Before each cold build the runner removed the target, Forge store and Forge home. Source, compiler installation, output and temp paths were fixed. The old compiler retained its release symbols and the new compiler used the project's release packaging. Each cold build was followed by a no-op and the same final-crate literal edit. `bench/windows/measure.c` timed wall and process-tree CPU. PE timestamp insertion was disabled for this build-time experiment.

| Pair | Order | ec72ad6 wall (s) | 110f62b wall (s) | ec72ad6 CPU (s) | 110f62b CPU (s) |
|---|---|---:|---:|---:|---:|
| 1 | old, new | 143.890 | 145.912 | 1103.688 | 1113.500 |
| 2 | new, old | 143.548 | 145.044 | 1108.234 | 1116.594 |
| 3 | old, new | 143.775 | 145.250 | 1104.891 | 1119.031 |

The cold minima increased by **1.496 s wall (+1.04%)** and **9.812 s CPU (+0.89%)**. The median paired increases were 1.496 s wall and 9.812 s CPU. All three wall differences were positive. The earlier 189.501 to 223.149 s increase on the loaded PC was substantially larger.

The carnet no-op minima were 1.684 to 1.602 s wall and 1.641 to 1.609 s CPU. Edit minima were 7.956 to 7.824 s wall and 18.203 to 15.094 s CPU. The complete 20,273,137-byte files had the same size in both modes. After clearing the PE checksum, all six paired cold and edited images had matching SHA-256 hashes up to the COFF symbol table. This comparison excludes the COFF symbols and strings.

## Runtime measurement

All variants in each sweep used the same bench source, dependency versions, paths and toolchain. The ordinary executable supplied the file sizes. A separate build bracketed the seven original operations with process counters, kept both Tokio workers and used a 180-second sync watchdog. Carnet checked its original workload invariants, including equality between the reader and writer after all 1,000 design updates. One measurement is the scenario median within a process. Each percentage compares the lowest of those medians for two variants across completed interleaved rounds. The variant order reversed each round. Each process had its own results directory.

### macOS

The baseline was `110f62b`. The test compilers added the code-generation changes through the indicated commit to that base. Both macOS sweeps measured process-wide retired host instructions with `proc_pid_rusage`. Intel binaries ran under Rosetta with whole-program Forge code generation enabled.

| Scenario | Arm64 baseline | Literal pools | Full stack | Rosetta baseline | Compact encoding | Through register reuse | Full stack |
|---|---:|---:|---:|---:|---:|---:|---:|
| Page open | 404,580,596 | -0.482% | -0.499% | 990,551,286 | -0.636% | -0.252% | -0.262% |
| Typing | 57,451 | +0.084% | -0.068% | 114,083 | +3.361% | -0.257% | -1.530% |
| Sync | 116,630,518,348 | -0.736% | -0.440% | 246,684,231,459 | +0.524% | -0.337% | +0.378% |
| Compaction | 385,756,255 | -0.411% | -0.435% | 885,129,391 | +0.020% | +0.140% | +0.207% |
| Design open | 798,512,872 | -0.705% | -0.811% | 1,829,486,835 | -0.253% | -0.260% | -0.161% |
| Design import | 5,048,806,527 | -2.390% | -2.557% | 9,235,320,115 | +0.084% | -0.078% | +0.163% |
| Local edit | 204,576 | +1.655% | +0.106% | 523,703 | -0.179% | -0.035% | +0.184% |

Both series completed seven rounds. The full stack met the +0.5% limit on both Macs. The earlier +3.113% Rosetta sync result measured +0.378% in this series. On arm64 the literal pools alone exceeded the limit on local edit. A separate eight-pair comparison of cleanup inlining alone measured +0.525% on typing. On Intel the compact encodings alone exceeded the limit on typing and sync. The two Win64 frame and padding changes together produced a byte-identical Intel Mac benchmark to the baseline. In eight further Rosetta pairs, their largest difference was +0.259%. Cleanup inlining alone increased Rosetta typing by 0.893%.

On arm64, the baseline, padding-only and register-reuse prefix benchmarks had identical full-file SHA-256 hashes. Sixteen alternating rounds of these identical binaries gave sync changes of +0.662% and +0.505% respectively. Even identical code can cross the stated gate on this concurrent scenario.

## Mac build-cache comparison

Three alternating rounds used an empty store, target and home for each cold build. Each build was followed by a final-crate literal edit. The current cache writes the selected dependency IR. A trial stored the byte ranges of omitted bodies and a digest of the source module, then reconstructed the selection from the original sidecars. Another compiler reverted only `4c98fa4`. All nine cold executables had the same full-file SHA-256, as did all nine edited executables. The first round shared the host with other compiler builds.

| Compiler | Cold min wall (s) | Cold min CPU (s) | Edit min wall (s) | Edit min CPU (s) |
|---|---:|---:|---:|---:|
| Current cache | 40.51 | 374.12 | 2.47 | 5.55 |
| Revert `4c98fa4` | 41.43 | 389.09 | 2.41 | 6.02 |
| Reconstruct from ranges | 38.92 | 373.68 | 2.47 | 6.03 |

The range trial saved 1.59 s minimum cold wall on this Mac. Minimum edit CPU increased by 0.48 s (+8.6%). It was set aside.

## Windows cache ablation

Three additional alternating pairs compared `110f62b` with an exact reversion of `4c98fa4` on that base. All other source changes and release packaging were common. The same offline build, source paths and edit were used.

| Pair | Order | Revert wall (s) | Current wall (s) | Revert CPU (s) | Current CPU (s) |
|---|---|---:|---:|---:|---:|
| 1 | revert, current | 171.443 | 170.987 | 1154.672 | 1276.516 |
| 2 | current, revert | 160.290 | 153.792 | 1221.719 | 1174.656 |
| 3 | revert, current | 152.687 | 180.873 | 1179.453 | 1246.391 |

Cold minima were 152.687 s wall / 1154.672 s CPU for the revert and 153.792 / 1174.656 s for the current cache. The revert was slower on wall in the first two pairs and faster by 28.187 s in the third. The median paired change from current to revert was +0.456 s wall. Edit minima were 8.503 / 18.547 s for the revert and 8.356 / 16.188 s for current. The current cache used less edit CPU in every pair. Its final bundle occupied 71,875,843 bytes.

A fourth adjacent baseline comparison during this later interval reversed direction. The current compiler took 180.873 s wall / 1246.391 s CPU and the following `ec72ad6` build took 210.204 / 1358.469 s. The same baseline had taken 143.548 s wall in the quiet series. This variation and the isolated revert results leave the cause of the small quiet-series difference unresolved. The verification branch keeps the cache and its measured edit benefit.

An independent native Windows comparison checked the IR parser and printer changed earlier in P1. The three largest sidecars belonged to carnet-server, loro-internal and esquisse-render. Across four alternating pairs per file, the sum of the per-file CPU minima for parsing fell from 2.2500 to 2.2031 s. Printing fell from 1.1719 to 0.9375 s. Every printed file's SHA-256 matched across compilers. Neither operation showed a CPU increase on these inputs.

Across seven more interleaved realworld no-op pairs, current and revert minima were 102.59 and 101.39 ms wall. Both used 78.125 ms minimum process-tree CPU. Their realworld stdout hashes both began with `a6eb2ed7`, matching the prior LLVM reference.

## Fixture checks

The cumulative x86 compiler through `c9d2015` passed release tests for the touched backend and optimizer crates, the driver and the rustc plugin. It matched LLVM stdout and exit status for all 24 standalone Rust programs at O0 and O3 on both Macs and both glibc Linux targets. The Linux arm64 inline-assembly fixture used its required CRC feature. The x64 Linux atomic128 fixture used a CX16 target specification with 128-bit atomics, rebuilt standard libraries and libatomic. Both Linux end-to-end suites, both 40-case Linux unwind runs and the Intel Mac end-to-end suite passed. The exact cache-revert trial separately passed both the Forge Cargo and lazy-library integration suites.

The standalone padding change passed the same Mac and Linux fixture, release, end-to-end and unwind checks as the register-reuse prefix. Both Linux workloads matched LLVM stdout. On x86_64 Linux, adding the prefix reduced realworld from 2,253,568 to 2,249,472 bytes and kept synbench at 1,278,064 bytes. On arm64 Linux, realworld stayed at 1,997,560 bytes and synbench at 1,214,416 bytes.
