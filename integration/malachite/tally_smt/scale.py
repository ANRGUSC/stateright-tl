#!/usr/bin/env python3
"""One command for bounded scaling and incremental-Z3 crossover measurements."""
import argparse
import csv
import json
import math
from pathlib import Path
import resource
import runpy
import statistics
import subprocess
import sys
import time

from scale_smt import compare, check

HERE = Path(__file__).resolve().parent
FIELDS = ("validators", "depth", "mode", "repetition", "states", "transitions",
          "result", "completed", "queries", "wall_s", "cpu_s", "internal_s",
          "setup_s", "solve_s", "stage")


def states_and_edges(n, depth):
    layer = [1] + [sum(math.comb(n, k) * 2**k for k in range(1, min(n, d)+1))
                   for d in range(1, depth+1)]
    return sum(layer), 2*n*sum(layer[:-1])


def measure(binary, n, depth, mode, repetition, deadline):
    cmd = ([str(binary), "scale", str(n), str(depth)] if mode == "explicit" else
           [sys.executable, str(HERE / "scale_smt.py"), str(n), str(depth), mode,
            "--timeout-ms", str(int(deadline*1000))])
    states, edges = states_and_edges(n, depth)
    row = dict(validators=n, depth=depth, mode=mode, repetition=repetition,
               states=states, transitions=edges)
    start = time.perf_counter()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        # Solver's internal cap is separate; allow a short grace for process cleanup.
        out = subprocess.check_output(cmd, text=True, timeout=deadline+2)
    except subprocess.TimeoutExpired:
        row.update(result="PROCESS_TIMEOUT", stage="process")
    else:
        if mode == "explicit":
            result = dict(x.split("=", 1) for x in out.split())
            assert result["result"] == "PASS"
            assert int(result["unique_states"]) == states
            assert int(result["generated_states"]) == edges+1
            row.update(result="PASS", completed=depth, internal_s=float(result["check_s"]))
        else:
            result = json.loads(out)
            if result["result"] == "UNSAT":
                assert result["completed"] == depth
            else:
                assert result["result"] in ("UNKNOWN", "TIMEOUT")
            row.update(result=result["result"], completed=result["completed"],
                       queries=result["queries"], internal_s=result["total_s"],
                       setup_s=result["setup_s"], solve_s=result["solve_s"], stage=result["stage"])
    row["wall_s"] = time.perf_counter() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    row["cpu_s"] = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("--validators", default="4,5,6,7,8,9,10,11,12",
                   help="comma-separated validator counts, each also the depth unless --depth given")
    p.add_argument("--depth", type=int)
    p.add_argument("--scopes", help="explicit comma-separated N:D pairs (overrides --validators/--depth)")
    p.add_argument("--repetitions", type=int, default=3)
    p.add_argument("--solver-timeout", type=float, default=8)
    p.add_argument("--explicit-timeout", type=float, default=45)
    p.add_argument("--modes", default="explicit,cold,rebuild,incremental,lemmas")
    p.add_argument("--output", type=Path,
                   default=HERE.parents[2] / "target/malachite/tally-smt/scale-results.csv")
    p.add_argument("--skip-validation", action="store_true", help="skip repeated differential validation only")
    args = p.parse_args()
    ns = list(map(int, args.validators.split(",")))
    scopes = ([tuple(map(int, item.split(":"))) for item in args.scopes.split(",")]
              if args.scopes else [(n, args.depth if args.depth is not None else n) for n in ns])
    modes = args.modes.split(",")
    if (not scopes or any(len(scope) != 2 for scope in scopes) or
            any(not 4 <= n <= 12 or not 1 <= d <= 24 for n, d in scopes) or
            args.repetitions < 1 or min(args.solver_timeout, args.explicit_timeout) <= 0 or
            not modes or any(m not in ("explicit", "cold", "rebuild", "incremental", "lemmas") for m in modes)):
        p.error("invalid scope/mode/time limit")
    # Reuse the original runner's pinned dependency build without importing its
    # module name (it imports the enclosing integration's run.py).
    binary = str(runpy.run_path(str(HERE / "run.py"))["build"](args.checkout))
    if not args.skip_validation:
        print("All-prefix differential, optimized BV encoding:", flush=True)
        for n, d in [(4, 4), (5, 3), (6, 3)]:
            print(f"  N={n}, D={d}: {compare(binary, n, d)} matched", flush=True)
        print("Local wrong threshold tests, N=6, D=6:", flush=True)
        explicit = subprocess.check_output([binary, "scale-mutant", "6", "6"], text=True)
        assert "result=FAIL" in explicit
        for mode in ("cold", "rebuild", "incremental", "lemmas"):
            r = check(6, 6, mode, 10000, wrong=True)
            assert r["result"] == "SAT" and r["witness"]
            replay = subprocess.check_output([binary, "scale-replay", "6", "6", r["witness"]], text=True)
            assert "fixture witness replayed: FAIL; default: PASS" in replay
            print(f"  {mode}: SAT, replay PASS ({r['witness']!r})", flush=True)
    with args.output.open("w", newline="") as f:
        w = csv.DictWriter(f, FIELDS, lineterminator="\n")
        w.writeheader()
        for n, depth in scopes:
            rows = {m: [] for m in modes}
            for rep in range(1, args.repetitions+1):
                # Alternate ordering to mitigate systematic thermal/host load effects.
                for mode in (modes if rep % 2 else list(reversed(modes))):
                    limit = args.explicit_timeout if mode == "explicit" else args.solver_timeout
                    row = measure(binary, n, depth, mode, rep, limit)
                    rows[mode].append(row)
                    w.writerow(row)
                    f.flush()
                    print(f"N={n} D={depth} rep={rep} {mode:11s} {row['result']:15s} "
                          f"wall={row['wall_s']:.4f}s", flush=True)
            print(f"N={n}, D={depth}, states={states_and_edges(n, depth)[0]:,} | "
                  + " | ".join(f"{m}: "
                      + (f"{statistics.median(r['wall_s'] for r in rs):.4f}s"
                         if all(r["result"] in ("PASS", "UNSAT") for r in rs)
                         else f"{sum(r['result'] in ('PASS', 'UNSAT') for r in rs)}/{len(rs)} completed")
                      for m, rs in rows.items()), flush=True)


if __name__ == "__main__":
    main()
