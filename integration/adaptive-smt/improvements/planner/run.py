"""Build, test, measure and simulate. One command: python3 run.py [--quick]

Writes results/*.csv and the tables in README.md (full runs only; --quick writes under
target/planner). --report rebuilds the tables from the CSV files, for --quick too.
Needs extraction/requirements.txt installed. Linux, Python 3.10+.
"""
import argparse
import csv
import math
import os
from pathlib import Path
import re
import resource
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from measure import Case, FIELDS, measure

TARGET = HERE.parents[3] / "target/planner"
BIN = TARGET / "release/planner"
FAST, SPLIT = "nfsqo", "nfsq"   # one query for all depths, and one query per depth
SWEEP = {                       # full bounds as in native/run.py, then tighter bounds
    "ack": [(n, n) for n in (4, 6, 8, 10, 12, 13, 14, 15, 16)] + [(16, 8), (16, 12)],
    "allocation": [(n, n) for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12)] + [(10, 5), (12, 6)],
    "queue": [(n, n + 2) for n in (3, 4, 5, 6, 7, 8, 9)] + [(9, 6), (9, 8)],
    "monitor": [(n, 2 * n) for n in (3, 4, 5, 6, 7, 8)] + [(8, 8), (8, 12)],
    "lock": [(n, n) for n in (4, 8, 12, 16)],
    "raft": [(n, 6) for n in (8, 64, 128, 256, 512, 1024, 2048, 4096)] + [(4096, 2)],
    "reno": [(n, 6) for n in (8, 64, 128, 256, 512, 1024, 2048, 4096)] + [(4096, 2)],
}
QUICK = {"allocation": [(5, 5), (9, 9)], "queue": [(6, 8), (8, 10)], "lock": [(8, 8)],
         "raft": [(256, 6), (2048, 6)]}
LIVE = [("ack", 14, 14), ("allocation", 8, 8), ("allocation", 10, 10), ("queue", 8, 10),
        ("monitor", 7, 14), ("lock", 16, 16), ("raft", 1024, 6), ("reno", 512, 6)]
GRID = [0, 1, 2, 3, 5, 7, 10, 14, 20, 25, 30, 40, 50, 70, 100, 150, 200]
TRUST = 0.25                    # chosen before looking at any result, not tuned
METRICS = ("wall", "cpu", "one")


def env():
    import z3
    d = os.path.dirname(z3.__file__)
    return dict(os.environ, Z3_SYS_Z3_HEADER=d + "/include/z3.h", Z3_LIBRARY_PATH_OVERRIDE=d + "/lib",
                LD_LIBRARY_PATH=d + "/lib", RUSTFLAGS="-L " + d + "/lib", CARGO_TARGET_DIR=str(TARGET))


def cmd(mode, cell, *rest):
    return [str(x) for x in (BIN, mode, *cell, 0, *rest)]


def name(cell):
    return "-".join(map(str, cell))


def model(case):
    return case.split("-")[0]


def write(path, fields, rows):
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fields)
        w.writeheader()
        w.writerows(rows)


def read(path):
    return list(csv.DictReader(open(path)))


def field(row, key):
    return float(re.search(rf"\b{key}=([\d.-]+)", row["output"])[1])


# ---- collect -------------------------------------------------------------------------

def collect(out, quick):
    scratch, log = out / "part.csv", out / "part.log"

    def go(cases, reps, **kw):
        log.unlink(missing_ok=True)
        rows = measure(cases, scratch, reps, **kw)
        scratch.unlink()
        bad = [r for r in rows if not int(r["ok"])]
        assert not bad, bad     # a missing cell would silently bias every policy
        lines = dict(x.rstrip("\n").split(" ", 1) for x in open(log)) if log.exists() else {}
        return rows, lines

    runs, traces, terms = [], [], []
    sweep = QUICK if quick else SWEEP
    for cell in [(m, *c) for m, cs in sweep.items() for c in cs]:
        case = name(cell)
        text = subprocess.check_output(cmd("terms", cell, FAST), text=True, env=env())
        terms.append(dict(case=case, **dict(x.split("=") for x in text.split()[1:])))
        rows, lines = go([Case(case, "plain", cmd("plain", cell), "^PASS"),
                          Case(case, "trace", cmd("trace", cell, log), "^PASS"),
                          Case(case, FAST, cmd("smt", cell, FAST, log), "^PASS"),
                          Case(case, SPLIT, cmd("smt", cell, SPLIT, log), "^PASS")], 3 if quick else 5)
        runs += rows
        # Runs that measure() discarded as noisy also wrote a line. Their pid is not here.
        for r in rows:
            pid = str(int(field(r, "id")))
            if r["method"] != "plain":
                traces.append(dict(case=case, method=r["method"], rep=r["rep"], series=lines[pid]))
    limit = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (resource.RLIM_INFINITY, limit[1]))  # valgrind maps a lot
    for cell in [("raft", 256, 6)] if quick else [("allocation", 8, 8), ("raft", 256, 6)]:
        runs += go([Case(name(cell), "plain", cmd("plain", cell), "PASS"),
                    Case(name(cell), "trace", cmd("trace", cell, log), "PASS")], 0, count_instructions=True)[0]
    resource.setrlimit(resource.RLIMIT_AS, limit)
    write(out / "runs.csv", FIELDS, runs)
    write(out / "terms.csv", ["case", "width", "nodes"], terms)
    write(out / "traces.csv", ["case", "method", "rep", "series"], traces)

    # Live runs. The estimate given to a model's cells never saw that model.
    data, live = load(out), []
    for cell in [("allocation", 9, 9), ("raft", 256, 6)] if quick else LIVE:
        case, cases = name(cell), []
        est = estimate(data, "constant", model(case))(case)
        for rule in ("delay:0", "delay:25", f"cost:{est:.2f}:{TRUST}"):
            for pause in (0, 1):
                for pin in (0, 1):
                    c = cmd("plan", cell, rule, FAST, pause, 50_000, 10**9)
                    cases.append(Case(case, f"{rule} {pause} {pin}", (["taskset", "-c", "0"] if pin else []) + c, "^PASS"))
        live += go(cases, 3 if quick else 5)[0]
    write(out / "live.csv", FIELDS, live)
    log.unlink(missing_ok=True)


# ---- data and estimates --------------------------------------------------------------

def load(out):
    """{case: dict(reps=[dict(B, S, setup, series, splits)], width, nodes, depth)}"""
    data = {r["case"]: dict(width=int(r["width"]), nodes=int(r["nodes"]), depth=int(r["case"].split("-")[2]), reps={})
            for r in read(out / "terms.csv")}
    def rep(r):
        return data[r["case"]]["reps"].setdefault(int(r["rep"]), {})
    for r in read(out / "runs.csv"):
        if r["rep"] == "callgrind":
            continue
        d = rep(r)
        d[r["method"]] = field(r, "ms")
        if r["method"] == FAST:
            d["setup"] = field(r, "ctx") + field(r, "unroll")
        if r["method"] == "trace":
            d["states"] = int(field(r, "states"))
    for r in read(out / "traces.csv"):
        if r["method"] != FAST:
            rep(r)[r["method"] + " series"] = r["series"]
    for d in data.values():
        d["reps"] = [dict(x, B=x["trace"], S=x[FAST]) for _, x in sorted(d["reps"].items())]
        d["S"] = statistics.median(x["S"] for x in d["reps"])
        d["B"] = statistics.median(x["B"] for x in d["reps"])
    return data


def gm(xs):
    return math.exp(statistics.fmean(map(math.log, xs)))


def solve(a, b):
    """Gaussian elimination for the tiny normal equations below."""
    n = len(b)
    m = [row[:] + [y] for row, y in zip(a, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(m[r][i]))
        m[i], m[p] = m[p], m[i]
        for r in range(n):
            if r != i:
                f = m[r][i] / m[i][i]
                m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return [m[i][n] / m[i][i] for i in range(n)]


FEATURES = {
    "constant": lambda d: [1.0],
    "width, depth": lambda d: [1.0, math.log(d["width"]), math.log(d["depth"])],
    "term nodes": lambda d: [1.0, math.log(d["nodes"])],
}


def estimate(data, kind, held_out):
    """Least squares for log SMT time on all other models, each model weighted equally."""
    train = [(FEATURES[kind](d), math.log(d["S"]), 1 / sum(model(o) == model(c) for o in data))
             for c, d in data.items() if model(c) != held_out]
    k = len(train[0][0])
    a = [[sum(w * x[i] * x[j] for x, _, w in train) + (1e-9 if i == j else 0) for j in range(k)] for i in range(k)]
    beta = solve(a, [sum(w * x[i] * y for x, y, w in train) for i in range(k)])
    return lambda case: math.exp(sum(b * x for b, x in zip(beta, FEATURES[kind](data[case]))))


# ---- simulation ----------------------------------------------------------------------

def cost(rep, start, pause):
    """(multi-core wall, CPU, single-core wall) of BFS with SMT started at `start` ms."""
    b, s = rep["B"], rep["S"]
    if start is None or b <= start:
        return b, b, b
    if pause:
        return (start + s,) * 3
    first = min(b - start, s)           # each engine runs this long before one is done
    # Z3 cannot be stopped while it creates its context and unrolls.
    smt = min(s, max(first, rep["setup"]))
    return start + first, start + first + smt, start + 2 * first


class Starts:
    """Start times, decided by the same Rust code the live scheduler runs."""
    def __init__(self, data):
        self.data, self.known = data, {}

    def ask(self, wanted):
        wanted = [w for w in dict.fromkeys(wanted) if w not in self.known]
        lines = [f"{rule} {self.data[c]['depth']} {self.data[c]['reps'][k]['trace series']}" for rule, c, k in wanted]
        text = subprocess.run([BIN, "offline"], input="".join(x + "\n" for x in lines), text=True,
                              capture_output=True, check=True, env=env()).stdout.splitlines()
        assert len(text) == len(wanted)
        for w, t in zip(wanted, text):
            self.known[w] = None if t == "never" else [float(x) for x in t.split()]

    def costs(self, rule, case, pause):
        """[(wall, cpu, one)] per repetition."""
        reps = self.data[case]["reps"]
        if rule == "smt":
            return [(r["S"],) * 3 for r in reps]
        self.ask([(rule, case, k) for k in range(len(reps))])
        starts = [self.known[rule, case, k] for k in range(len(reps))]
        return [cost(r, t and t[0], pause) for r, t in zip(reps, starts)]

    def regret(self, rule, case, pause):
        """Per metric, geometric mean over repetitions of cost / min(BFS, SMT)."""
        got = self.costs(rule, case, pause)
        best = [min(r["B"], r["S"]) for r in self.data[case]["reps"]]
        return [gm(c[i] / b for c, b in zip(got, best)) for i in range(3)]


def by_model(cases, values):
    """Geometric mean over models of the geometric mean over a model's cells."""
    groups = {}
    for c, v in zip(cases, values):
        groups.setdefault(model(c), []).append(v)
    return gm(gm(g) for g in groups.values())


def policies(data, starts):
    """{label: (what was fitted, pause -> case -> rule)}. LOMO = never saw the case's model."""
    cases = list(data)
    starts.ask([(f"delay:{d}", c, k) for d in GRID for c in cases for k in range(len(data[c]["reps"]))])

    def best_delay(train, pause):
        # Wall time alone always favours 0, so the delay is fitted to CPU.
        return min(GRID, key=lambda d: by_model(train, [starts.regret(f"delay:{d}", c, pause)[1] for c in train]))
    memo = {}

    def fitted(key, make):
        if key not in memo:
            memo[key] = make()
        return memo[key]

    def lomo(kind, c):
        return fitted((kind, model(c)), lambda: estimate(data, kind, model(c)))(c)

    def lomo_delay(p, c):
        return fitted(("delay", p, model(c)), lambda: best_delay([x for x in cases if model(x) != model(c)], p))
    hindsight = {p: best_delay(cases, p) for p in (False, True)}
    return {
        "BFS only": ("", lambda p, c: "never"),
        "SMT only": ("", lambda p, c: "smt"),
        "immediate race": ("", lambda p, c: "delay:0"),
        "delay 25 ms": ("", lambda p, c: "delay:25"),
        "best delay": (f"hindsight: {hindsight[False]} / {hindsight[True]} ms", lambda p, c: f"delay:{hindsight[p]}"),
        "learned delay": ("LOMO", lambda p, c: f"delay:{lomo_delay(p, c)}"),
        "ski, constant": ("LOMO", lambda p, c: f"delay:{lomo('constant', c):.3f}"),
        "ski, width+depth": ("LOMO", lambda p, c: f"delay:{lomo('width, depth', c):.3f}"),
        "ski, true SMT time": ("cheats", lambda p, c: f"delay:{data[c]['S']:.3f}"),
        "extrapolate, constant": ("LOMO", lambda p, c: f"cost:{lomo('constant', c):.3f}:0"),
        "guarded, constant": ("LOMO", lambda p, c: f"cost:{lomo('constant', c):.3f}:{TRUST}"),
        "guarded, width+depth": ("LOMO", lambda p, c: f"cost:{lomo('width, depth', c):.3f}:{TRUST}"),
        "extrapolate, true SMT time": ("cheats", lambda p, c: f"cost:{data[c]['S']:.3f}:0"),
    }


# ---- report --------------------------------------------------------------------------

def table(title, head, rows):
    show = lambda x: f"{x:.2f}" if isinstance(x, float) else str(x)
    return "\n".join([f"### {title}", "| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
                     + ["| " + " | ".join(map(show, r)) + " |" for r in rows]) + "\n"


def error(x):
    return max(x, 1 / x)


def report(out):
    data = load(out)
    cases, models = list(data), list(dict.fromkeys(map(model, data)))
    starts = Starts(data)
    pol = policies(data, starts)
    rules = {(l, p, c): f(p, c) for l, (_, f) in pol.items() for p in (False, True) for c in cases}
    starts.ask([(r, c, k) for (_, _, c), r in rules.items() if r != "smt" for k in range(len(data[c]["reps"]))])
    regret = {k: starts.regret(r, k[2], k[1]) for k, r in rules.items()}
    parts, total, worst = [], {}, {}
    body = []
    for l, (fit, _) in pol.items():
        for p in (False, True):
            if p and l in ("BFS only", "SMT only"):
                continue
            row = [l, "" if l in ("BFS only", "SMT only") else "pause" if p else "race", fit]
            for i, m in enumerate(METRICS):
                values = [regret[l, p, c][i] for c in cases]
                total[l, p, m], worst[l, p, m] = by_model(cases, values), max(values)
                row += [total[l, p, m], worst[l, p, m]]
            ms = [sum(statistics.fmean(x[i] for x in starts.costs(rules[l, p, c], c, p)) for c in cases) for i in range(2)]
            body.append(row + [round(x) for x in ms])
    parts.append(table(f"Simulated regret against the oracle, {len(cases)} cells, {len(models)} models",
                       ["policy", "BFS while SMT runs", "fitted", "wall, mean", "wall, worst", "CPU, mean", "CPU, worst",
                        "1-core wall, mean", "1-core wall, worst", "sum of wall ms", "sum of CPU ms"], body))
    shown = ["delay 25 ms", "learned delay", "ski, constant", "ski, width+depth", "guarded, constant", "guarded, width+depth"]
    for i, title in ((1, "CPU"), (0, "wall")):
        body = []
        for m in models:
            mine = [c for c in cases if model(c) == m]
            body.append([m, len(mine)] + [f"{gm(v):.2f} / {max(v):.2f}" for l in shown
                                          for v in [[regret[l, False, c][i] for c in mine]]])
        parts.append(table(f"{title} regret per held-out model, racing (mean / worst cell)", ["held-out model", "cells"] + shown, body))

    # How good are the two estimates that a planner needs?
    body, spread = [], [d["S"] for d in data.values()]
    err = {}
    for kind in FEATURES:
        ratio = {c: estimate(data, kind, model(c))(c) / data[c]["S"] for c in cases}
        err[kind] = by_model(cases, [error(r) for r in ratio.values()])
        body.append([kind + ", LOMO", err[kind], max(map(error, ratio.values())), max(ratio, key=lambda c: error(ratio[c]))])
    half = []
    for c, d in data.items():
        for r in d["reps"]:
            t = [float(x) for x in r[SPLIT + " series"].split(";")]
            inc = [b - a for a, b in zip(t, t[1:])]
            h = len(inc) // 2               # depths 0..h-1 have been solved
            q = h // 2
            if q >= 1:
                ratio = max(inc[h - 1] / inc[q - 1], 1e-3) ** (1 / (h - q))
                guess = t[h] + sum(inc[h - 1] * ratio ** j for j in range(1, len(inc) - h + 1))
                half.append((c, guess / t[-1]))
    body.append([f"per-depth times of `{SPLIT}`, seen to half depth", by_model(*zip(*[(c, error(x)) for c, x in half])),
                 *max((error(x), c) for c, x in half)])
    parts.append(table(f"Error of SMT time estimates, as a factor (SMT time itself spans {min(spread):.1f} to {max(spread):.1f} ms)",
                       ["estimate", "mean", "worst", "worst cell"], body))
    body = []
    for t in (2, 5, 10, 20):
        keys = [(f"predict:{t}", c, k) for c in cases for k, r in enumerate(data[c]["reps"]) if r["B"] >= 2 * t]
        starts.ask(keys)
        rows = []
        for key in keys:
            r = data[key[1]]["reps"][key[2]]
            if starts.known[key] and r["B"] > starts.known[key][0]:
                at, guess = starts.known[key]
                rows.append((key[1], guess / (r["B"] - at), at / (r["B"] - at), (guess > r["S"]) == (r["B"] - at > r["S"]),
                             (at > r["S"]) == (r["B"] - at > r["S"])))
        if rows:
            names = [x[0] for x in rows]
            body.append([t, len(set(names)), by_model(names, [error(max(x[1], 1e-3)) for x in rows]), max(error(max(x[1], 1e-3)) for x in rows),
                         by_model(names, [error(x[2]) for x in rows]), max(error(x[2]) for x in rows)]
                        + [f"{100 * statistics.fmean(x[i] for x in rows):.0f}%" for i in (3, 4)])
    parts.append(table("Predicting the remaining BFS time, for cells whose BFS runs at least twice as long as the observation",
                       ["observed ms", "cells", "extrapolation: mean factor", "worst", "\"as long again\": mean factor", "worst",
                        "extrapolation picks the right side of SMT time", "\"as long again\" does"], body))

    live = {}
    for r in read(out / "live.csv"):
        live.setdefault((r["case"], r["method"]), []).append((field(r, "ms"), field(r, "cpu")))
    groups = {}
    for (c, method), got in live.items():
        rule, pause, pin = method.split()
        sim = starts.costs(rule, c, pause == "1")
        sim = statistics.median(x[2] if pin == "1" else x[0] for x in sim), statistics.median(x[1] for x in sim)
        real = [statistics.median(x[i] for x in got) for i in (0, 1)]
        groups.setdefault((rule.split(":")[0] + (":" + rule.split(":")[1] if rule[0] == "d" else ""), pause, pin), []).append(
            (real[0] / sim[0], real[1] / sim[1]))
    body, off = [], []
    for (rule, pause, pin), v in groups.items():
        off += [error(x) for row in v for x in row]
        body.append([rule, "pause" if pause == "1" else "race", "one" if pin == "1" else "all", len(v)]
                    + [x for i in (0, 1) for col in [[row[i] for row in v]] for x in (gm(col), min(col), max(col))])
    parts.append(table("Live scheduler over simulator, ratio of medians", [
        "rule", "BFS while SMT runs", "cores", "cells", "wall: mean", "min", "max", "CPU: mean", "min", "max"], body))

    over = {c: statistics.median(r["trace"] for r in d["reps"]) / statistics.median(r["plain"] for r in d["reps"]) for c, d in data.items()}
    long = {c: x for c, x in over.items() if data[c]["B"] > 10} or over
    ins = {(r["case"], r["method"]): int(r["instructions"]) for r in read(out / "runs.csv") if r["instructions"]}
    body = [["wall, cells over 10 ms", len(long), gm(long.values()), max(long.values())]]
    body += [[f"instructions, {c}", 1, *[ins[c, "trace"] / ins[c, "plain"]] * 2] for c in dict.fromkeys(c for c, _ in ins)]
    parts.append(table("Probed BFS over plain BFS", ["measure", "cells", "mean", "worst"], body))

    def claim(text, a, b):
        return [text, a, b, "yes" if a < b else "**NO**"]
    broken = checked = 0
    for (l, p, c), rule in rules.items():
        if rule == "smt":
            continue
        for k, got in enumerate(starts.costs(rule, c, p)):
            t, rep = starts.known[rule, c, k], data[c]["reps"][k]
            if t and rep["B"] > t[0] > 0:
                s, best = rep["S"], min(t[0], rep["S"])
                bound = [(t[0] + s) / best, (t[0] + (1 if p else 2) * s) / best]
                checked += 1
                broken += any(x > y * min(rep["B"], s) * (1 + 1e-9) for x, y in zip(got, [bound[0], bound[1], bound[1]]))
    parts.append(table("Do the conclusions above still hold?", ["claim (left < right)", "left", "right", "holds"], [
        claim("immediate race has lower mean wall regret than a 25 ms delay", total["immediate race", False, "wall"], total["delay 25 ms", False, "wall"]),
        claim("a 25 ms delay has lower mean CPU regret than an immediate race", total["delay 25 ms", False, "cpu"], total["immediate race", False, "cpu"]),
        claim("learned delay over guarded extrapolation (constant estimate), mean CPU regret, is under 1.05",
              total["learned delay", False, "cpu"] / total["guarded, constant", False, "cpu"], 1.05),
        claim("the same for mean wall regret", total["learned delay", False, "wall"] / total["guarded, constant", False, "wall"], 1.05),
        claim("learned delay has lower mean CPU regret than the 25 ms delay", total["learned delay", False, "cpu"], total["delay 25 ms", False, "cpu"]),
        claim("a constant SMT estimate has a lower mean error than the width+depth fit", err["constant"], err["width, depth"]),
        claim("pausing BFS lowers mean CPU regret of the learned delay", total["learned delay", True, "cpu"], total["learned delay", False, "cpu"]),
        claim(f"simulated costs above the proved bound, out of {checked}", broken, 1),
        claim("live and simulated medians differ by a mean factor under 1.25", gm(off), 1.25),
    ]))
    body = []
    for c, d in data.items():
        last = d["reps"][0]["trace series"].split("|")[0].split(";")[-1].split(",")
        third = []                      # share of the per-depth run spent on the deepest third
        for r in d["reps"]:
            t = [float(x) for x in r[SPLIT + " series"].split(";")]
            third.append(1 - t[-1 - (len(t) - 1) // 3] / t[-1])
        body.append([c, d["reps"][0]["states"], last[2], d["B"], d["S"], statistics.median(r[SPLIT] for r in d["reps"]),
                     f"{100 * statistics.median(third):.0f}%", d["width"], d["nodes"]])
    parts.append(table("Cells, median ms inside the process", ["model-size-depth", "states", "transitions, at least", "BFS",
                                                               f"SMT `{FAST}`", f"SMT `{SPLIT}`",
                                                               "of which deepest third of depths", "width", "term nodes"], body))
    return "\n".join(parts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--report", action="store_true")
    a = p.parse_args()
    out = TARGET / "quick" if a.quick else HERE / "results"
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run(["cargo", "build", "-j2", "--release", "--locked"], cwd=HERE, env=env(), check=True)
    if not a.report:
        subprocess.run(["cargo", "test", "-j2", "--release", "--locked"], cwd=HERE, env=env(), check=True)
        os.environ["LD_LIBRARY_PATH"] = env()["LD_LIBRARY_PATH"]
        hard = resource.getrlimit(resource.RLIMIT_AS)[1]
        resource.setrlimit(resource.RLIMIT_AS, (4 << 30, hard))
        collect(out, a.quick)
    text = report(out)
    print(text)
    if not a.quick:
        readme = HERE / "README.md"
        head, _, rest = readme.read_text().partition("<!-- results -->\n")
        _, _, tail = rest.partition("<!-- /results -->")
        readme.write_text(f"{head}<!-- results -->\n{text}<!-- /results -->{tail}")


if __name__ == "__main__":
    main()
