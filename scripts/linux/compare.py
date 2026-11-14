#!/usr/bin/env python3
"""Forge vs LLVM on aarch64 Linux, from a Mac.

Every single-file program of a directory is cross-compiled on the host with
rustc's LLVM backend and with rustc_codegen_forge (same flags), linked in
the Linux container (scripts/linux/cc.sh) and run there. Outputs must be
identical; runtimes are the minimum user+system CPU time of N interleaved
runs, measured inside the container (native arm64).

Usage: scripts/linux/compare.py [--dir bench/programs] [--runs 5] [--opt 3]
                                [--filter nbody] [--plugin PATH]
"""

import argparse
import json
import math
import os
import resource
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / "target-linux" / "compare"
TARGET = "aarch64-unknown-linux-gnu"
RUSTC = [str(Path.home() / ".cargo/bin/rustc"), "+nightly"]

# Runs inside the container: argv = runs, binaries...; prints JSON
# {binary: {"time": min cpu seconds, "out": stdout, "code": exit status}}.
TIMER = r"""
import json, os, subprocess, sys, resource
runs, bins = int(sys.argv[1]), sys.argv[2:]
res = {b: {"time": None, "out": None, "code": 0} for b in bins}
for _ in range(runs):
    for b in bins:
        r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        p = subprocess.run([b], capture_output=True)
        r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        dt = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
        e = res[b]
        e["code"] = e["code"] or p.returncode
        e["out"] = p.stdout.decode("utf-8", "replace") + p.stderr.decode("utf-8", "replace")[-500:]
        e["time"] = dt if e["time"] is None else min(e["time"], dt)
print(json.dumps(res))
"""


def cpu_run(cmd, env):
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    return p, (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)


def compile_one(src, out, opt, plugin, env):
    cmd = RUSTC + ["--edition=2021", f"-Copt-level={opt}", "-Cpanic=abort", "-Cdebuginfo=0", "--target", TARGET,
                   "-C", f"linker={HERE / 'cc.sh'}", str(src), "-o", str(out)]
    if plugin:
        cmd.insert(2, f"-Zcodegen-backend={plugin}")
    p, dt = cpu_run(cmd, env)
    return p.returncode == 0, dt, (p.stderr or p.stdout)[-3000:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default=str(ROOT / "bench" / "programs"))
    ap.add_argument("--opt", default="3")
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--filter", default="")
    ap.add_argument("--plugin", default=str(ROOT / "target-plugin/release/librustc_codegen_forge.dylib"))
    args = ap.parse_args()

    subprocess.run([str(HERE / "container.sh"), "up"], check=True, capture_output=True)
    OUT.mkdir(parents=True, exist_ok=True)
    tmp = ROOT / "target-linux" / "tmp"
    tmp.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, TMPDIR=str(tmp))
    timer = OUT / "timer.py"
    timer.write_text(TIMER)

    rows, bad = [], 0
    for src in sorted(Path(args.dir).glob("*.rs")):
        name = src.stem
        if args.filter and args.filter not in name:
            continue
        llvm, forge = OUT / f"{name}.llvm", OUT / f"{name}.forge"
        ok, llvm_ct, err = compile_one(src, llvm, args.opt, None, env)
        if not ok:
            print(f"{name}: LLVM compile failed\n{err}", file=sys.stderr)
            continue
        ok, forge_ct, err = compile_one(src, forge, args.opt, args.plugin, env)
        if not ok:
            print(f"{name}: FORGE COMPILE FAILED\n{err}", file=sys.stderr)
            bad += 1
            continue
        p = subprocess.run([str(HERE / "exec.sh"), "python3", str(timer), str(args.runs), str(llvm), str(forge)],
                           capture_output=True, text=True)
        if p.returncode != 0:
            print(f"{name}: run failed: {p.stderr[-1000:]}", file=sys.stderr)
            bad += 1
            continue
        res = json.loads(p.stdout)
        l, f = res[str(llvm)], res[str(forge)]
        same = l["out"] == f["out"] and l["code"] == f["code"]
        if not same:
            bad += 1
            (OUT / f"{name}.llvm.txt").write_text(l["out"])
            (OUT / f"{name}.forge.txt").write_text(f["out"])
        rows.append((name, same, l["time"], f["time"], llvm_ct, forge_ct, f["code"]))

    print(f"{'program':<16} {'output':<9} {'llvm s':>8} {'forge s':>8} {'forge/llvm':>10}   {'compile llvm':>12} {'forge':>7}")
    ratios = []
    for name, same, lt, ft, lc, fc, code in rows:
        ratio = ft / lt if lt and lt > 0.005 else float("nan")
        if same and not math.isnan(ratio):
            ratios.append(ratio)
        status = "same" if same else f"DIFF({code})"
        print(f"{name:<16} {status:<9} {lt:8.3f} {ft:8.3f} {ratio:10.3f}   {lc:12.2f} {fc:7.2f}")
    if ratios:
        geo = math.exp(sum(math.log(r) for r in ratios) / len(ratios))
        print(f"runtime geomean forge/llvm: {geo:.3f} over {len(ratios)} programs (min of {args.runs} runs)")
    if rows:
        lc, fc = sum(r[4] for r in rows), sum(r[5] for r in rows)
        print(f"compile CPU: llvm {lc:.2f}s, forge {fc:.2f}s ({lc / fc:.2f}x less with forge, link included)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
