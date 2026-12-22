"""Test, sweep all partitions, run the online strategies, print the tables.

    python3 run.py            everything
    python3 run.py --quick    tests and a small sweep, about a minute
    python3 run.py --tables   only print tables from the recorded CSV files
    python3 run.py --counts   only redo the Callgrind counts, which tolerate load

A full run replaces the block between the results markers in README.md.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import contextlib
import csv
import importlib.util
import io
import os
from pathlib import Path
import subprocess
import statistics
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = ROOT / "target/partition"
BIN = TARGET / "release/partition"
Z3_LIB = Path(importlib.util.find_spec("z3").origin).parent / "lib"
os.environ["LD_LIBRARY_PATH"] = f"{Z3_LIB}:{os.environ.get('LD_LIBRARY_PATH', '')}".rstrip(":")
sys.path.insert(0, str(HERE.parent))
from measure import Case, FIELDS, instructions, measure, medians  # noqa: E402

# `scramble` was constructed after the others to exhibit a gap. Never pool it.
INSTANCES = [("peterson", 4)] + [(m, w) for m in ("dualrail", "abp", "raft", "reno")
                                 for w in (4, 8, 12, 16)]
INSTANCES += [(m, w) for m in ("gbn", "scramble") for w in (4, 8, 12)]
QUICK = [("peterson", 4), ("dualrail", 8), ("abp", 8), ("raft", 8), ("reno", 8)]
MODELS = list(dict.fromkeys(m for m, _ in INSTANCES))
COUNTED = [("abp", 8, (0, 3, 31)), ("dualrail", 12, (0, 3, 15)), ("raft", 12, (0, 1, 7)),
           ("reno", 12, (0, 3, 15)), ("gbn", 4, (11, 15)), ("scramble", 8, (0, 1, 7))]
STRATEGIES = ["static", "extremes", "prior", "dovetail", "doubling"]


def out(*args, timeout=120):
    r = subprocess.run([BIN, *map(str, args)], capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout.strip(), r.stderr


def info(model, w):
    names, full, natural, guess = out("info", model, w, 0)[1].split()
    return names.split(","), int(full), int(natural), int(guess)


def build():
    env = 'source "$1" && shift && exec "$@"'
    for cmd in (["build"], ["test", "-q"]):
        subprocess.run(["bash", "-c", env, "_", HERE.parent / "env.sh", "cargo", cmd[0], "--release",
                        "--locked", "-j2", "--target-dir", TARGET, *cmd[1:]], cwd=HERE, check=True)


def tests(quick):
    """Width 4, every mask: exact reachable set, and mutant caught and replayed.
    Quick mode leaves out the two slowest reachable-set comparisons."""
    jobs = [("diff", m, 4, 0) for m in MODELS]
    for m in MODELS:
        for k in range(info(m, 4)[1] + 1):
            jobs.append(("solve", m, 4, 1, k))
            if not (quick and m == "gbn" and k < 2):
                jobs.append(("reach", m, 4, 0, k))
    # Mutants again at a larger width, for the natural and both extreme masks.
    for m in MODELS[1:]:
        _, full, natural, _ = info(m, 8)
        jobs += [("solve", m, 8, 1, k) for k in {0, natural, full}]

    def one(job):
        code, text, err = out(*job)
        good = (code == 1 and text.startswith("VIOLATION replayed") if job[0] == "solve"
                else code == 0 and text.startswith("EQUAL"))
        assert good, (job, code, text, err[-500:])
        return job[0]
    start = time.time()
    with ThreadPoolExecutor(2) as pool:
        done = Counter(pool.map(one, jobs))
    print(f"tests passed in {time.time()-start:.0f} s: {done['diff']} step comparisons, "
          f"{done['reach']} exact reachable sets, {done['solve']} replayed mutants", flush=True)


def save(rows, path):
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        w.writeheader()
        w.writerows(rows)


def repeated(cases, reps, limit):
    """One repetition of all cases, more only of those that finished. Each
    measure() call holds the machine-wide lock for a bounded time."""
    rows = []
    with tempfile.NamedTemporaryFile(suffix=".csv") as tmp:
        for rep in range(reps):
            chunk, budget = [], 0
            for case in cases + [None]:
                if case and rep and not all(r["ok"] for r in rows if r["method"] == case.method):
                    continue
                if chunk and (case is None or budget + limit > 150):
                    rows += [dict(r, rep=rep) for r in measure(chunk, tmp.name, reps=1)]
                    chunk, budget = [], 0
                if case:
                    chunk.append(case)
                    budget += limit
            cases = cases[1:] + cases[:1]
    # Every instance here is safe, so any other completed verdict is a bug.
    wrong = [r for r in rows if not r["ok"] and r["output"] != "TIMEOUT" and "UNKNOWN" not in r["output"]]
    assert not wrong, wrong
    return rows


def sweep(instances, reps, limit, path):
    rows = []
    for m, w in instances:
        name = f"{m}-{w}"
        full = info(m, w)[1]
        rows += repeated([Case(name, str(k), [BIN, "solve", m, w, 0, k], "^SAFE", limit)
                          for k in range(full, -1, -1)], reps, limit)
        print("swept", name, flush=True)
        save(rows, path)
    return rows


def online(instances, swept, reps, limit, path):
    best, rows = complete(swept), []
    for m, w in instances:
        name = f"{m}-{w}"
        if not any(v[0] for k, v in best.items() if k[0] == name):
            continue  # No mask finishes, so there is nothing to regret.
        rows += repeated([Case(name, s, [BIN, "select", m, w, 0, s], "^SAFE", limit)
                          for s in STRATEGIES], reps, limit)
        print("selected", name, flush=True)
        save(rows, path)


def callgrind(path):
    """Extremes and best-looking mix of a few cells that finish quickly."""
    rows = []
    for m, w, masks in COUNTED:
        for k in masks:
            case = Case(f"{m}-{w}", str(k), [BIN, "solve", m, w, 0, k], "^SAFE")
            _, text, _ = out(*case.cmd[1:])
            rows.append({**dict.fromkeys(FIELDS, ""), "case": case.case, "method": case.method, "ok": 1,
                         "rep": "callgrind", "instructions": instructions(case), "output": text})
    save(rows, path)


def load(path):
    rows = list(csv.DictReader(open(path)))
    for r in rows:
        r["ok"] = int(r["ok"])
        r["wall_ms"] = float(r["wall_ms"] or 0)
    return rows


def complete(rows):
    """Medians, but a cell that failed any repetition counts as unfinished."""
    return {k: (t if good == tries else None, good, tries) for k, (t, good, tries) in medians(rows).items()}


def tables(sweep_csv, select_csv, limit):
    rows = load(sweep_csv)
    med = complete(rows)
    names = list(dict.fromkeys(r["case"] for r in rows))
    over = f">{limit*1000:.0f}"

    def ms(x):
        return over if x is None else f"{x:.1f}" if x < 100 else f"{x:.0f}"

    print(f"\n### Partition sweep (median ms, timeout {limit:g} s)\n")
    print("| Instance | Best explicit set | Best | All explicit | All symbolic | Natural split | "
          "Slowest | Finished | Within 2x of best | Mix gain |\n|---|---|" + "---:|" * 8)
    base = {}
    for name in names:
        m, w = name.split("-")
        cols, full, natural, _ = info(m, w)
        t = {k: med[name, str(k)][0] for k in range(full + 1)}
        done = {k: v for k, v in t.items() if v is not None}
        if not done:
            print(f"| {name} | none finished |" + f" {over} |" * 5 + f" 0/{full+1} | | |")
            continue
        b = min(done, key=done.get)
        base[name] = done[b]
        chosen = "all" if b == full else ",".join(c for i, c in enumerate(cols) if b >> i & 1) or "none"
        extremes = [t[k] for k in (0, full) if t[k] is not None]
        mixed = [v for k, v in done.items() if k not in (0, full)]
        # Best extreme over best proper mix. Above 1 means a mix wins.
        gain = ("" if not extremes and not mixed else
                f"≥{limit*1000/min(mixed):.2f}" if not extremes else
                f"{min(extremes)/min(mixed):.2f}" if mixed else f"≤{min(extremes)/limit/1000:.4f}")
        print(f"| {name} | {chosen} | {ms(done[b])} | {ms(t[full])} | {ms(t[0])} | {ms(t[natural])} | "
              f"{ms(max(done.values()) if len(done) == len(t) else None)} | {len(done)}/{full+1} | "
              f"{sum(v <= 2*done[b] for v in done.values())} | {gain} |")

    rows2 = load(select_csv)
    med2, cap = complete(rows2), max(limit * 6, 30)
    print("\n### Online strategies (median ms, regret = time / time of the best mask in the sweep)\n")
    print("| Instance | Best mask | " + " | ".join(STRATEGIES) + " |\n|---|" + "---:|" * (1 + len(STRATEGIES)))
    regret = {s: {} for s in STRATEGIES}
    for name in dict.fromkeys(r["case"] for r in rows2):
        cells = []
        for s in STRATEGIES:
            t = med2[name, s][0]
            if t is None:
                cells.append(f">{cap*1000:.0f} (>{cap*1000/base[name]:.0f}x)")
            else:
                cells.append(f"{ms(t)} ({t/base[name]:.1f}x)")
            regret[s][name] = (t or cap * 1000) / base[name]
        print(f"| {name} | {ms(base[name])} | " + " | ".join(cells) + " |")
    for title, pick in (("six pre-chosen models", lambda n: "scramble" not in n),
                        ("of these, best mask at least 20 ms", lambda n: "scramble" not in n and base[n] >= 20)):
        sel = [n for n in regret["static"] if pick(n)]
        if not sel:
            continue
        gm = [f"{statistics.geometric_mean(regret[s][n] for n in sel):.2f}x" for s in STRATEGIES]
        mx = [f"{max(regret[s][n] for n in sel):.1f}x" for s in STRATEGIES]
        lost = [str(sum(med2[n, s][0] is None for n in sel)) for s in STRATEGIES]
        print(f"| Geometric mean, {title} | | " + " | ".join(gm) + " |")
        print(f"| Worst, {title} | | " + " | ".join(mx) + " |")
        print(f"| Not finished, {title} | | " + " | ".join(lost) + " |")
    failed = [r for r in rows + rows2 if not r["ok"]]
    print(f"\nA cell with any failed repetition is shown as unfinished: {len(failed)} failed runs, of which "
          f"{sum(r['output'] != 'TIMEOUT' for r in failed)} gave up early (UNKNOWN, such as the BFS state limit).")
    print("\nAn unfinished run enters the summary at its cap, so those rows are lower bounds.")
    dirty = [float(r["foreign_cpu_s"]) / max(r["wall_ms"] / 1e3, 1e-3) for r in rows + rows2]
    findings(med, base, regret, limit)
    print(f"\nMean CPU used by other processes during runs: {statistics.mean(dirty):.2f} cores.")


def findings(med, base, regret, limit):
    """The statements the README relies on, recomputed from the data."""
    print("\n### Computed findings (six pre-chosen models only)\n")
    wins, near, natural_ratio, instances = [], [], [], [n for n in base if "scramble" not in n]
    for name in instances:
        m, w = name.split("-")
        _, full, natural, _ = info(m, w)
        ends = [med[name, str(k)][0] or limit * 1000 for k in (0, full)]
        mix = min((med[name, str(k)][0] or 1e9) for k in range(1, full))
        if mix * 1.1 < min(ends):
            wins.append(f"{name} ({min(ends)/mix:.2f}x)")
        near.append(sum((med[name, str(k)][0] or 1e9) <= 2 * base[name] for k in range(full + 1)))
        natural_ratio.append((med[name, str(natural)][0] or limit * 1000) / base[name])
    print(f"* A proper mix beat both extremes by more than 10% on {len(wins)} of {len(instances)} "
          f"finished instances: {', '.join(wins) or 'none'}. An unfinished extreme counts at the timeout.")
    print(f"* Median number of masks within twice the best: {statistics.median(near):g}.")
    print(f"* The natural split cost {statistics.geometric_mean(natural_ratio):.2f}x the best mask "
          f"(geometric mean, unfinished runs at the timeout), at worst {max(natural_ratio):.1f}x.")
    means = {s: statistics.geometric_mean(regret[s][n] for n in instances) for s in STRATEGIES}
    print("* Strategies by mean regret, best first: " +
          ", ".join(f"{s} {means[s]:.2f}x" for s in sorted(means, key=means.get)) + ".")


def count_table(path):
    print("\n### Callgrind counts (whole process, unaffected by machine load)\n\n"
          "| Instance | Explicit variables | Million instructions | Nodes or states | Transitions | "
          "Solver queries | Projections |\n|---|---|---:|---:|---:|---:|---:|")
    for r in csv.DictReader(open(path)):
        m, w = r["case"].split("-")
        cols, full, *_ = info(m, w)
        k = int(r["method"])
        f = dict(x.split("=") for x in r["output"].split() if "=" in x)
        label = "all" if k == full else ",".join(c for i, c in enumerate(cols) if k >> i & 1) or "none"
        print(f"| {r['case']} | {label} | {int(r['instructions'])/1e6:.0f} | "
              f"{f['explicit'] if k == full else f['nodes']} | {f['transitions'] if k == full else ''} | "
              f"{f['queries']} | {f['projections']} |")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--quick", action="store_true")
    p.add_argument("--tables", action="store_true")
    p.add_argument("--counts", action="store_true")
    p.add_argument("--skip-tests", action="store_true")
    p.add_argument("--reuse-sweep", action="store_true", help="keep sweep.csv, redo what comes after it")
    p.add_argument("--reps", type=int, default=3)
    a = p.parse_args()
    folder = TARGET if a.quick else HERE  # Quick runs never overwrite recorded data.
    paths = folder / "sweep.csv", folder / "select.csv"
    counts = HERE / "counts.csv"
    limit = 1 if a.quick else 5
    r = dict(case="c", method="m", rep=0, wall_ms=1.0)
    assert complete([dict(r, ok=1), dict(r, ok=0)])["c", "m"] == (None, 1, 2)
    build()
    if a.counts:
        callgrind(counts)
        return update("counts", lambda: count_table(counts))
    if not a.tables:
        if not a.skip_tests:
            tests(a.quick)
        reps = 1 if a.quick else a.reps
        chosen = QUICK if a.quick else INSTANCES
        rows = load(paths[0]) if a.reuse_sweep else sweep(chosen, reps, limit, paths[0])
        online(chosen, rows, reps, max(limit * 6, 30), paths[1])
        if not a.quick:
            callgrind(counts)
            update("counts", lambda: count_table(counts))
            return update("results", lambda: tables(*paths, limit))
    tables(*paths, limit)


def update(marker, show):
    """Print a report and put it between its markers in the README."""
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        show()
    print(text.getvalue())
    readme = HERE / "README.md"
    begin, end = f"<!-- {marker}:start -->", f"<!-- {marker}:end -->"
    head, rest = readme.read_text().split(begin)
    readme.write_text(head + begin + text.getvalue().rstrip() + "\n\n" + end + rest.split(end)[1])


if __name__ == "__main__":
    main()
