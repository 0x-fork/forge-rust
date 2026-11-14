#!/usr/bin/env python3
"""cargo vs forge, end to end: release build, install, binary size, binary speed.

For each project, four ways to get a release binary:

* `cargo`       : `cargo build --release` (LLVM, the project's profile)
* `cargo best`  : the same with lto=fat, codegen-units=1, -Ctarget-cpu=native
                  (the best runtime cargo can give)
* `forge cold`  : `forge build --release` with an empty shared store
* `forge warm`  : `forge build --release` of a second copy of the project,
                  same store (dependencies already built once)

and, for realworld, `cargo install --path` vs `forge install --path`: of a
fresh copy (empty store), and of the copy that was just built. The installs
are timed in the same round as the builds, so that both see the same machine
load; the installed binaries must print what cargo's build prints.

Every timing is `/usr/bin/time -p` (wall, and user+sys CPU of cargo and all
rustc processes), min of N interleaved runs, fresh target dirs. Binary speed
is the min of 7 runs in cycles (`/usr/bin/time -l`). Outputs are compared.

Usage: bench/cargo_vs_forge.py [--runs 3] [--work DIR] [--input FILE]
  (synbench's input defaults to $FORGE_SYN_INPUT; without one it is skipped)
"""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CARGO = [str(Path.home() / ".cargo/bin/cargo"), "+nightly"]
TRIPLE = "aarch64-apple-darwin"
FORGE = ROOT / "target-plugin/release/forge"
PLUGIN = ROOT / "target-plugin/release/librustc_codegen_forge.dylib"


def timed(cmd, cwd, env):
    p = subprocess.run(["/usr/bin/time", "-p"] + cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(f"{' '.join(map(str, cmd))} failed in {cwd}:\n{p.stderr[-3000:]}")
    t = {k: float(v) for k, v in re.findall(r"^(real|user|sys)\s+([\d.]+)$", p.stderr, re.M)[-3:]}
    return t["real"], t["user"] + t["sys"]


def cycles(binary, args, runs=7):
    best, out = None, None
    for _ in range(runs):
        p = subprocess.run(["/usr/bin/time", "-l", str(binary)] + args, capture_output=True, text=True)
        c = int(re.search(r"(\d+)\s+cycles elapsed", p.stderr).group(1))
        best = c if best is None else min(best, c)
        out = p.stdout
    return best, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--work", default=None)
    ap.add_argument("--input", default=os.environ.get("FORGE_SYN_INPUT"))
    a = ap.parse_args()
    work = Path(a.work or tempfile.mkdtemp(prefix="cargo-vs-forge-"))
    work.mkdir(parents=True, exist_ok=True)
    projects = {"realworld": (ROOT / "bench/realworld", "realworld", [])}
    if a.input:
        projects["synbench"] = (ROOT / "bench/compile/synbench", "synbench", [a.input])
    base = dict(os.environ)
    for k in ["RUSTFLAGS", "CARGO_TARGET_DIR", "RUSTC_WRAPPER"]:
        base.pop(k, None)
    best_env = dict(base, CARGO_PROFILE_RELEASE_LTO="fat", CARGO_PROFILE_RELEASE_CODEGEN_UNITS="1", RUSTFLAGS="-Ctarget-cpu=native")
    forge_env = dict(base, FORGE_BACKEND=str(PLUGIN))
    build = ["build", "--release", "--target", TRIPLE]

    rows = []
    inst = {k: [] for k in ["cargo install", "forge install", "cargo install, built", "forge install, built"]}
    for name, (src, binname, args) in projects.items():
        res = {k: [] for k in ["cargo", "cargo best", "forge cold", "forge warm"]}
        bins = {}
        for r in range(a.runs):
            d = work / f"{name}-{r}"
            shutil.rmtree(d, ignore_errors=True)
            for k in ["cargo", "cargo best", "forge cold", "forge warm"]:
                proj = d / k.replace(" ", "-")
                shutil.copytree(src, proj, ignore=shutil.ignore_patterns("target"))
            store = d / "store"
            res["cargo"].append(timed(CARGO + build, d / "cargo", base))
            res["cargo best"].append(timed(CARGO + build, d / "cargo-best", best_env))
            fe = dict(forge_env, FORGE_STORE=str(store))
            res["forge cold"].append(timed([FORGE] + build, d / "forge-cold", fe))
            res["forge warm"].append(timed([FORGE] + build, d / "forge-warm", fe))
            for k in res:
                bins[k] = d / k.replace(" ", "-") / "target" / TRIPLE / "release" / binname
            if name != "realworld":
                continue
            # install: a fresh copy (empty store), then the copy built above.
            for k in ["cargo install", "forge install"]:
                proj = d / k.replace(" ", "-")
                shutil.copytree(src, proj, ignore=shutil.ignore_patterns("target"))
                for built, where in [("", proj), (", built", d / ("cargo" if k.startswith("cargo") else "forge-cold"))]:
                    root = d / f"root-{k[0]}{len(built)}"
                    cmd = (CARGO if k.startswith("cargo") else [FORGE]) + ["install", "--path", ".", "--root", str(root), "--target", TRIPLE]
                    env = dict(base) if k.startswith("cargo") else dict(forge_env, FORGE_STORE=str(d / "store-install"))
                    inst[k + built].append(timed(cmd, where, dict(env, CARGO_TARGET_DIR=str(where / "target"))))
                    bins[k + built] = root / "bin" / binname
        speed = {k: cycles(b, args) for k, b in bins.items()}
        ref = speed["cargo"][1]
        for k, (c, out) in speed.items():
            if out != ref:
                raise SystemExit(f"{name}: {k} output differs from cargo's")
        for k in res:
            wall = min(x[0] for x in res[k])
            cpu = min(x[1] for x in res[k])
            rows.append((name, k, wall, cpu, bins[k].stat().st_size, speed[k][0]))

    def ratio(x, y):
        return f"{x / y:.2f}x"

    print(f"\n{'project':<10} {'how':<11} {'wall s':>7} {'cpu s':>7} {'size KB':>8} {'Mcycles':>9}  vs cargo (build wall / cpu / run)")
    for name in projects:
        r = [x for x in rows if x[0] == name]
        c = next(x for x in r if x[1] == "cargo")
        for x in r:
            print(f"{x[0]:<10} {x[1]:<11} {x[2]:>7.2f} {x[3]:>7.2f} {x[4] / 1024:>8.0f} {x[5] / 1e6:>9.1f}  "
                  f"{ratio(c[2], x[2])} faster / {ratio(c[3], x[3])} less / {ratio(c[5], x[5])} faster")
    print()
    best = {k: (min(x[0] for x in v), min(x[1] for x in v)) for k, v in inst.items()}
    for k, (wall, cpu) in best.items():
        print(f"{k:<21} wall {wall:6.2f} s   cpu {cpu:6.2f} s")
    for built in ["", ", built"]:
        c, f = best["cargo install" + built], best["forge install" + built]
        print(f"forge install{built} is {c[0] / max(f[0], 0.01):.2f}x faster (wall), {c[1] / max(f[1], 0.01):.2f}x less CPU")
    cold = next(x for x in rows if x[:2] == ("realworld", "forge cold"))
    print(f"forge install vs forge build (cold store): {best['forge install'][0] - cold[2]:+.2f} s wall, {best['forge install'][1] - cold[3]:+.2f} s cpu")
    print(f"\nwork dir: {work}")


if __name__ == "__main__":
    main()
