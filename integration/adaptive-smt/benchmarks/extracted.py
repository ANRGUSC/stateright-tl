"""Rotate engine order and include extraction, startup and scheduler cleanup."""
import csv
import resource
from statistics import median
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "extraction"))
from run import PINS, build, run, TARGET


def cpu():
    t = resource.getrusage(resource.RUSAGE_CHILDREN)
    return t.ru_utime + t.ru_stime


def main():
    build()
    with (TARGET / "extraction.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow("model size depth rep mode outcome winner wall_ms child_cpu_ms states".split())
        for name in PINS:
            for size in (8, 256, 512, 1024, 2048):
                scope = name, size, 6, False
                modes = ["bfs", "smt", "auto"]
                rows = {k: [] for k in modes}
                winners = []
                for rep in range(3):
                    for mode in modes[rep:] + modes[:rep]:
                        before = cpu()
                        r = run(scope, mode)
                        cost = cpu()-before
                        ms = r["seconds"]*1000
                        w.writerow([name, size, 6, rep+1, mode, r["result"], r["winner"],
                                    round(ms, 4), round(cost*1000, 4), r.get("states")])
                        out.flush()
                        if r["result"] != "BOUNDED_SAFE" or r["errors"]:
                            raise RuntimeError(r)
                        rows[mode].append(ms)
                        if mode == "auto":
                            winners.append(r["winner"])
                print(name, size, *(round(median(rows[k]), 2) for k in modes), winners, flush=True)


if __name__ == "__main__":
    main()
