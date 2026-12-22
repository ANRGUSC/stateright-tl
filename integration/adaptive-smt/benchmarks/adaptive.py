"""Reproduce wall and child CPU costs including scheduling and loser cleanup."""
import argparse
import csv
import resource
from pathlib import Path
from statistics import median

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engine"))
from hybrid import build, run, ROOT

SCOPES = [
    ("ack", 4, 4), ("ack", 14, 14),
    ("allocation", 4, 4), ("allocation", 10, 10),
    ("queue", 3, 4), ("queue", 9, 11),
    ("lock", 4, 4), ("lock", 16, 32),
    ("monitor", 3, 4), ("monitor", 8, 10),
    ("malachite", 4, 4), ("malachite", 10, 10),
]


def cpu():
    t = resource.getrusage(resource.RUSAGE_CHILDREN)
    return t.ru_utime + t.ru_stime


def main():
    p = argparse.ArgumentParser()
    p.add_argument("checkout", type=Path)
    p.add_argument("--output", type=Path, default=ROOT / "target/adaptive/results.csv")
    args = p.parse_args()
    build(args.checkout)
    with args.output.open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("model n depth rep mode result winner wall_s child_cpu_s states launched".split())
        for name, n, d in SCOPES:
            modes = ["bfs", "smt", "auto"]
            times = {k: [] for k in modes}
            winners = []
            for rep in range(3):
                for mode in modes[rep:] + modes[:rep]:
                    before = cpu()
                    r = run((name, n, d, False), mode)
                    used = cpu()-before
                    w.writerow([name, n, d, rep+1, mode, r["result"], r["winner"],
                                round(r["seconds"], 6), round(used, 6), r.get("states", ""),
                                "+".join(r["launched"])])
                    f.flush()
                    if r["result"] != "BOUNDED_SAFE" or r["errors"]:
                        raise RuntimeError(r)
                    times[mode].append(r["seconds"])
                    if mode == "auto":
                        winners.append(r["winner"])
            print(name, n, d, *[round(1000*median(times[k]), 2) for k in modes], winners, flush=True)


if __name__ == "__main__":
    main()
