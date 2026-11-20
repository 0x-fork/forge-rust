#!/usr/bin/env python3
"""Measure two Forge builds against two locked checkouts of the same package.

Pass the directories containing each forge binary and its matching plugin.
The last arguments are a Cargo build or bench command, e.g.
    -- build --release --target aarch64-apple-darwin
Results are JSON lines. The optional network counts cover Cargo HTTP
diagnostics visible on stderr. A private registry's access log also sees
requests from subprocesses whose stderr a driver captures.
The Cargo home, Forge store and target directories are temporary.
"""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


def tree_bytes(root):
    return sum(p.stat().st_size for p in root.rglob("*") if p.is_file())


def binaries(directory):
    if os.name == "nt":
        return directory / "forge.exe", directory / "rustc_codegen_forge.dll"
    extension = "dylib" if sys.platform == "darwin" else "so"
    return directory / "forge", directory / f"librustc_codegen_forge.{extension}"


def measure(work, pair, checkouts, command, run, label, network):
    forge, backend = pair
    cargo, store = work / "cargo", work / "store"
    env = dict(os.environ, CARGO_HOME=str(cargo), FORGE_STORE=str(store),
               FORGE_BACKEND=str(backend), FORGE_HOME=str(work / "forge-home"),
               CCACHE_DIR=str(work / "ccache"))
    if network:
        env.update(CARGO_HTTP_DEBUG="true", CARGO_LOG="network=debug")
    if os.name == "nt":
        env.setdefault("FORGE_CARGO", shutil.which("cargo") or "cargo")
        env.setdefault("FORGE_EXPERIMENTAL_WINDOWS", "1")
        env.setdefault("CARGO_BUILD_JOBS", "16")
    first, second = checkouts
    for phase, checkout in (("cold", first), ("warm", first), ("second", second)):
        target = work / ("second-target" if phase == "second" else "target")
        if phase != "cold":
            env["CARGO_NET_OFFLINE"] = "true"
        env["CARGO_TARGET_DIR"] = str(target)
        start = time.monotonic()
        result = subprocess.run([forge, *command], cwd=checkout, env=env, capture_output=True)
        wall = time.monotonic() - start
        if result.returncode:
            for line in (result.stdout + result.stderr).splitlines(keepends=True):
                if b"http-debug:" not in line:
                    sys.stderr.buffer.write(line)
            raise SystemExit(result.returncode)
        archives = list(cargo.glob("registry/cache/*/*.crate"))
        summaries = re.findall(rb"^forge: \d+ units? from the store[^\r\n]*", result.stderr, re.M)
        row = dict(run=run, variant=label, phase=phase, wall_s=round(wall, 3),
                   store_bytes=tree_bytes(store), cargo_bytes=tree_bytes(cargo),
                   archives=len(archives), archive_bytes=sum(p.stat().st_size for p in archives),
                   summary=summaries[-1].decode() if summaries else "")
        if network:
            gets = re.findall(rb"http-debug: > GET [^\r\n]*", result.stderr)
            lengths = re.findall(rb"http-debug: < content-length: (\d+)", result.stderr, re.I)
            row.update(http_gets=len(gets), http2_gets=sum(b"HTTP/2" in g for g in gets),
                       content_lengths=len(lengths), response_content_bytes=sum(map(int, lengths)))
        print(json.dumps(row), flush=True)
        if phase == "cold":
            for cache in (target, store, work / "forge-home", work / "ccache"):
                if cache.exists():
                    shutil.rmtree(cache)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("before", "after", "first", "second", "work"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--network", action="store_true", help="count HTTP GETs and reported response content lengths")
    parser.add_argument("cargo", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.cargo[1:] if args.cargo[:1] == ["--"] else args.cargo
    if not command or command[0] not in ("build", "bench") or args.runs < 1:
        parser.error("supply a build or bench command and a positive run count")
    if "--" in command or any(a.split("=")[0] in ("--target-dir", "--artifact-dir", "--out-dir", "--manifest-path") for a in command):
        parser.error("the benchmark selects both the checkout and output directories")
    if "--locked" not in command:
        command.append("--locked")
    checkouts = [args.first.resolve(), args.second.resolve()]
    if checkouts[0] == checkouts[1] or any(not (p / "Cargo.toml").is_file() for p in checkouts):
        parser.error("supply two distinct package or workspace directories")
    variants = [(name, binaries(getattr(args, name).resolve())) for name in ("before", "after")]
    if any(not f.is_file() for _, pair in variants for f in pair):
        parser.error("each Forge directory must contain the executable and its backend")
    args.work.mkdir(parents=True, exist_ok=True)
    # Reuse the same absolute paths for both variants. Only this newly
    # allocated directory and its children belong to the benchmark.
    with tempfile.TemporaryDirectory(prefix="forge-cache-", dir=args.work.resolve()) as name:
        work = Path(name) / "run"
        for run in range(1, args.runs + 1):
            order = variants if run % 2 else reversed(variants)
            for label, pair in order:
                work.mkdir()
                measure(work, pair, checkouts, command, run, label, args.network)
                shutil.rmtree(work)


if __name__ == "__main__":
    main()
