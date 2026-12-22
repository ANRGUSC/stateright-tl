#!/usr/bin/env python3
"""Run the bounded differential tally experiment; see README.md."""
import argparse
import json
from pathlib import Path
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "integration/malachite"))
from run import pinned, REV


def build(checkout):
    crates = pinned(checkout) / "code" / "crates"
    folder = ROOT / "target" / "malachite" / "tally-smt"
    folder.mkdir(parents=True, exist_ok=True)
    manifest = folder / "Cargo.toml"
    manifest.write_text(f"""[workspace]
[package]
name = "malachite-tally-smt"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "tally"
path = {json.dumps(str(HERE / "tally.rs"))}
[dependencies]
stateright = {{path = {json.dumps(str(ROOT))}}}
malachitebft-core-types = {{package = "arc-malachitebft-core-types", path = {json.dumps(str(crates / "core-types"))}}}
malachitebft-core-votekeeper = {{package = "arc-malachitebft-core-votekeeper", path = {json.dumps(str(crates / "core-votekeeper"))}}}
[profile.release]
debug-assertions = true
overflow-checks = true
""")
    # A frozen lockfile is kept alongside the experiment.
    shutil.copyfile(HERE / "dependencies.lock", folder / "Cargo.lock")
    subprocess.run(["cargo", "build", "--release", "--locked",
                    "--target-dir", str(folder / "target")], cwd=folder, check=True)
    return folder / "target" / "release" / "tally"


def timed(command):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter()
    out = subprocess.check_output(command, text=True)
    wall = time.perf_counter() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return out.strip(), wall, cpu


def callgrind(command):
    """Whole-process guest instructions (including startup), not hardware counters."""
    if not shutil.which("valgrind"):
        print("  Callgrind Ir: unavailable (valgrind not installed)")
        return
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "callgrind.out"
        result = subprocess.run(["valgrind", "--tool=callgrind",
                                 f"--callgrind-out-file={path}", *command],
                                text=True, capture_output=True)
        if result.returncode:
            print("  Callgrind failed:", result.stderr.strip())
            return
        lines = path.read_text().splitlines()
        events = next(line for line in lines if line.startswith("events:"))
        assert events.split()[1:] == ["Ir"], events
        summary = next(line for line in lines if line.startswith("summary:"))
        count = int(summary.split()[1])
        print(f"  Callgrind Ir (one whole-process run)={count:,}")


def benchmark(commands, repetitions, perf, instr):
    print(f"Fresh-process timings, median of {repetitions} runs (build and differential excluded):")
    samples = {name: [] for name in commands}
    for _ in range(repetitions):
        for name, command in commands.items():
            out, wall, cpu = timed(command)
            samples[name].append((out, wall, cpu))
    for name, rows in samples.items():
        command = commands[name]
        print(name, rows[0][0])
        print(f"  wall median={statistics.median(r[1] for r in rows):.6f}s "
              f"range=[{min(r[1] for r in rows):.6f},{max(r[1] for r in rows):.6f}]s "
              f"CPU median={statistics.median(r[2] for r in rows):.6f}s")
        # Internal times are printed as name=value in the checkers' output.
        for token in rows[0][0].split():
            key, _, _ = token.partition("=")
            if key.endswith("_s"):
                vals = [float(dict(t.split("=", 1) for t in r[0].split())[key]) for r in rows]
                print(f"  {key} median={statistics.median(vals):.9f}s")
        if perf:
            if not shutil.which("perf"):
                print("  instructions/cycles: unavailable (perf not installed)")
            else:
                result = subprocess.run(["perf", "stat", "-r", str(repetitions), "-e",
                                         "instructions,cycles,task-clock", "--", *command],
                                        text=True, capture_output=True)
                print(result.stderr.strip())
                if result.returncode:
                    print("  instructions/cycles unavailable (perf failed)")
        if instr:
            callgrind(command)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Malachite checkout at the existing integration pin")
    parser.add_argument("--repetitions", type=int, default=7)
    parser.add_argument("--perf", action="store_true", help="also attempt perf hardware counts")
    parser.add_argument("--callgrind", action="store_true",
                        help="also count guest user-space instructions with Valgrind")
    args = parser.parse_args()
    if args.repetitions < 1:
        parser.error("repetitions must be positive")
    print("Malachite pin:", REV, flush=True)
    binary = str(build(args.checkout))
    smt = [sys.executable, str(HERE / "smt.py")]
    print(subprocess.check_output(["rustc", "--version"], text=True).strip())
    benchmark({"explicit": [binary, "check"], "SMT": [*smt, "check"]},
              args.repetitions, args.perf, args.callgrind)
    print("Negative control (explicit):", subprocess.check_output([binary, "mutant"], text=True).strip())
    witness = subprocess.check_output([*smt, "mutant"], text=True).strip()
    print("Negative control (SMT): SAT witness", witness)
    print(subprocess.check_output([binary, "replay", witness], text=True).strip())
    print(subprocess.check_output([*smt, "compare", binary], text=True).strip())


if __name__ == "__main__":
    main()
