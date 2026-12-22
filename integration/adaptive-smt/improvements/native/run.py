"""Build, verify and benchmark. One command: python3 run.py [--quick]

Writes results/*.csv and refreshes the tables in README.md (full runs only).
Needs extraction/requirements.txt installed. Linux, Python 3.10+.
--report only rebuilds the tables from the CSV files.
"""
import argparse
import csv
import itertools
import json
import math
import os
from pathlib import Path
import random
import re
import resource
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
sys.path[:0] = [str(HERE.parent), str(BASE / "engine"), str(BASE / "extraction")]
from measure import Case, FIELDS, contention, measure
import hybrid
import run as extraction

TARGET = hybrid.ROOT / "target/native-smt"
BIN = TARGET / "release/native-smt"
SOLVERS = TARGET / "solvers"
BEST = "nfsqo"      # recommended encoding (see README)
SAME = "nfsq"       # same options, one incremental query per depth
RACES = ("bfs", "smt-best", "race", "race 20 ms late")
EXTRACTED = ("raft", "reno")
SWEEP = {           # model: [(size, depth)]
    "ack": [(n, n) for n in (4, 6, 8, 10, 12, 14, 16)],
    "allocation": [(n, n) for n in (3, 4, 5, 6, 7, 8, 9, 10, 12)],
    "queue": [(n, n + 2) for n in (3, 4, 5, 6, 7, 8, 9)],
    "monitor": [(n, 2 * n) for n in (3, 4, 5, 6, 7, 8)],
    "lock": [(n, n) for n in (4, 8, 16)],
    "raft": [(n, 6) for n in (8, 64, 128, 256, 512, 1024, 2048, 4096)],
    "reno": [(n, 6) for n in (8, 64, 128, 256, 512, 1024, 2048, 4096)],
}
QUICK = {"allocation": [(4, 4), (8, 8)], "raft": [(8, 6), (512, 6)]}
CELLS = [("ack", 10, 10), ("allocation", 8, 8), ("queue", 8, 10), ("monitor", 6, 12),
         ("lock", 16, 16), ("raft", 512, 6), ("reno", 512, 6), ("allocation", 12, 12),
         ("reno", 4096, 6)]


def z3_env():
    import z3
    d = os.path.dirname(z3.__file__)
    return dict(os.environ, Z3_SYS_Z3_HEADER=d + "/include/z3.h", Z3_LIBRARY_PATH_OVERRIDE=d + "/lib",
                LD_LIBRARY_PATH=d + "/lib", RUSTFLAGS="-L " + d + "/lib",
                CARGO_TARGET_DIR=str(TARGET))


def build():
    # env.sh may already be sourced. The original builds must not see its flags.
    os.environ.pop("RUSTFLAGS", None)
    hybrid.build()
    extraction.build()
    subprocess.run(["cargo", "build", "-j2", "--release", "--locked"], cwd=HERE, env=z3_env(), check=True)
    if not (SOLVERS / "bin/python").exists():
        subprocess.run([sys.executable, "-m", "venv", SOLVERS], check=True)
    subprocess.run([SOLVERS / "bin/pip", "install", "-q", "--disable-pip-version-check",
                    "bitwuzla==0.11.1", "z3-solver==4.15.4.0"], check=True)
    os.environ["LD_LIBRARY_PATH"] = z3_env()["LD_LIBRARY_PATH"]


def native(mode, model, n, depth, *rest, mutant=0):
    return [str(x) for x in (BIN, mode, model, n, depth, mutant, *rest)]


def old(mode, model, n, depth, mutant=0):
    if model in EXTRACTED:
        return list(map(str, extraction.native((model, n, depth, mutant), mode)))
    return list(map(str, hybrid.rust((model, n, depth, mutant), mode)))


def old_smt(model, n, depth):
    scope = json.dumps([model, n, depth, False])
    if model in EXTRACTED:
        return [sys.executable, extraction.__file__, "_worker", scope]
    return [sys.executable, hybrid.__file__, "_worker", scope, "20000"]


def verify():
    """Concrete ports equal the original binaries, then the Rust tests cover Z3."""
    out = subprocess.check_output
    trees = [(m, 3, 4) for m in hybrid.MODELS[:-1]] + [("raft", 16, 4), ("reno", 16, 3)]
    for mutant in (0, 1):
        for scope in trees:
            a = out(old("tree", *scope, mutant=mutant), text=True)
            assert a == out(native("tree", *scope, mutant=mutant), text=True), scope
            print("tree equal", *scope, "mutant" if mutant else "", a.count("\n"), "prefixes")
    rng = random.Random(1)
    compared = 0
    for model, mutant, _ in itertools.product(EXTRACTED, (0, 1), range(150)):
        actions = [str(rng.randrange(4096)) for _ in range(12)]
        # The original replay prints every state, then asserts the last one is bad.
        a = subprocess.run(old("replay", model, 4096, 12, mutant) + actions, capture_output=True, text=True).stdout
        b = out(native("trace", model, 4096, 12, *actions, mutant=mutant), text=True)
        assert [r.lstrip("| ") for r in a.splitlines()] == b.splitlines() and b.count("\n") == 12
        compared += 12
    print("random large-input states equal", compared)
    subprocess.run(["cargo", "test", "-j2", "--release", "--locked"], cwd=HERE, env=z3_env(), check=True)


def save(name, rows, out):
    with open(out / (name + ".csv"), "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        w.writeheader()
        w.writerows(rows)


def bench(out, quick):
    reps = 3 if quick else 7
    scratch = out / "part.csv"

    def go(cases, reps=reps):
        rows = measure(cases, scratch, reps)
        scratch.unlink()
        failed = {(r["case"], r["method"], r["output"][-60:]) for r in rows if not r["ok"]}
        for f in sorted(failed):
            print("not ok:", *f)
        return rows

    rows = []
    for model, cells in (QUICK if quick else SWEEP).items():
        cases = []
        for n, depth in cells:
            cell = model, n, depth
            name = f"{model}-{n}-{depth}"
            for method, cmd in {
                "old-bfs": old("bfs", *cell), "bfs": native("bfs", *cell), "fix": native("fix", *cell),
                "old-smt": old_smt(*cell), "smt": native("smt", *cell, SAME),
                "smt-best": native("smt", *cell, BEST), "race": native("race", *cell, BEST),
                "race-20ms": native("race", *cell, BEST, 20)}.items():
                cases.append(Case(name, method, cmd, "^PASS", 20))
        # One cell per lock hold, so that others can measure in between.
        for part in (cases[i:i + 8] for i in range(0, len(cases), 8)):
            rows += go(part, reps if quick else 5)
    save("sweep", rows, out)

    small = [("ack", 4, 4), ("raft", 8, 6)] if quick else [("ack", 4, 4), ("lock", 4, 4), ("raft", 8, 6), ("reno", 8, 6)]
    cases = [Case("start", "noop", [BIN, "noop"]), Case("start", "context", [BIN, "ctx"]),
             Case("start", "python", [sys.executable, "-c", "print(1)"]),
             Case("start", "python+z3", [sys.executable, "-c", "import z3; print(1)"])]
    cases += [Case("first check", f"{q} {e}", [BIN, "check", e, q]) for q in ("one", "square") for e in ("q", "-")]
    for model, n, depth in small + CELLS[:2 if quick else None]:
        name = f"{model}-{n}-{depth}"
        cases += [Case(name, "old-smt", [sys.executable, HERE / "old_path.py",
                                         json.dumps([model, n, depth, False])], "^PASS"),
                  Case(name, SAME, native("smt", model, n, depth, SAME), "^PASS"),
                  Case(name, BEST, native("smt", model, n, depth, BEST), "^PASS")]
    save("breakdown", go(cases), out)

    names = ["".join(c for c, on in zip("nfsqo", bits) if on) or "-" for bits in itertools.product((1, 0), repeat=5)]
    names += ["fsqp", "nfsqp", "qp"]
    rows = []
    for model, n, depth in CELLS[1:2] if quick else CELLS:
        rows += go([Case(f"{model}-{n}-{depth}", e, native("smt", model, n, depth, e), "^PASS") for e in names],
                   3 if quick else 5)
    save("encodings", rows, out)

    cases = []
    for model, n, depth in CELLS[1:2] if quick else CELLS:
        for e in ("nfs", "f"):
            path = TARGET / f"{model}-{n}-{depth}-{e}.smt2"
            path.write_text(subprocess.check_output(native("export", model, n, depth, e), text=True))
            cases += [Case(f"{model}-{n}-{depth} {e}", s, [SOLVERS / "bin/python", HERE / "second_solver.py", s, path],
                           "^unsat", 20) for s in ("z3", "bitwuzla")]
    save("second-solver", go(cases), out)

    near = [("allocation", 7, 7)] if quick else [("ack", 12, 12), ("allocation", 7, 7), ("queue", 7, 9),
                                                 ("raft", 256, 6), ("reno", 256, 6)]
    cases = [Case("start", "noop", [BIN, "noop"]), Case("start", "context", [BIN, "ctx"])]
    for cell in near:
        cases += [Case("-".join(map(str, cell)), m, native(mode, *cell, *rest), "^PASS") for m, mode, rest in
                  (("bfs", "bfs", ()), ("smt", "smt", (SAME,)), ("smt-best", "smt", (BEST,)))]
    limit = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (resource.RLIM_INFINITY, limit[1]))  # valgrind maps a lot
    save("callgrind", [r for r in measure(cases, scratch, 0, True)], out)
    scratch.unlink()
    resource.setrlimit(resource.RLIMIT_AS, limit)


def load(out, name):
    return list(csv.DictReader(open(out / (name + ".csv"))))


def med(rows, key="wall_ms", need=True):
    """{(case, method): median}, only when every repetition succeeded."""
    groups = {}
    for r in rows:
        value = r[key] if key in r else (re.search(rf"\b{key}=([\d.]+)", r["output"]) or [0, "nan"])[1]
        groups.setdefault((r["case"], r["method"]), []).append((r["ok"] == "1", float(value)))
    return {k: statistics.median(v for _, v in g) if all(ok for ok, _ in g) else math.inf for k, g in groups.items()}


def table(head, rows):
    def cell(x):
        if isinstance(x, float):
            return "failed" if x == math.inf else "" if x != x else f"{x:.1f}"
        return str(x)
    return "\n".join(["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
                     + ["| " + " | ".join(map(cell, r)) + " |" for r in rows]) + "\n"


def crossover(cells, bfs, smt):
    """Smallest interval from which SMT stays faster at every larger size."""
    wins = [s < b for b, s in zip(bfs, smt)]
    k = len(wins)
    while k and wins[k - 1]:
        k -= 1
    if k == len(wins):
        return "BFS wins throughout" if not any(wins) else "BFS wins at the largest"
    return f"{cells[k - 1]} to {cells[k]}" if k else f"below {cells[0]}"


def report(out):
    assert crossover([1, 2], [2, 1], [1, 2]) == "BFS wins at the largest"
    parts = [contention(sum((load(out, f) for f in ("sweep", "breakdown", "encodings", "second-solver")), [])), ""]
    rows = load(out, "sweep")
    wall, cpu = med(rows), med(rows, "cpu_ms")
    states = {(r["case"], r["method"]): re.search(r"^PASS (\S+) states=(\d+)", r["output"]) for r in rows}
    cases = list(dict.fromkeys(r["case"] for r in rows))
    methods = ["old-bfs", "bfs", "fix", "old-smt", "smt", "smt-best", "race", "race-20ms"]
    body = []
    for c in cases:
        m = states.get((c, "bfs"))
        body.append([c, m[2] if m else "", "yes" if m and m[1] == "unbounded" else "no"]
                    + [wall[c, x] for x in methods])
    parts += ["### Size sweep, median wall ms per process", table(
        ["model-size-depth", "states", "fixpoint within depth"] + methods, body)]
    models = list(dict.fromkeys(c.split("-")[0] for c in cases))
    body = []
    for (unit, data), model in itertools.product((("wall", wall), ("CPU", cpu)), models):
        mine = [c for c in cases if c.startswith(model + "-")]
        sizes = [c.split("-")[1] for c in mine]
        col = {x: [data[c, x] for c in mine] for x in methods}
        body.append([unit] + [model] + [crossover(sizes, col[b], col[s]) for b, s in (
            ("old-bfs", "old-smt"), ("bfs", "old-smt"), ("bfs", "smt"), ("bfs", "smt-best"), ("fix", "smt-best"))])
    parts += ["### Size at which SMT becomes and stays faster", table(
        ["by", "model", "old BFS vs old SMT", "depth-free BFS vs old SMT", "vs native SMT", "vs native best",
         "unbounded BFS vs native best"], body)]
    body = []
    decided, drain = med(rows, "decided"), med(rows, "drain")
    for c in cases:
        if min(wall[c, "bfs"], wall[c, "smt-best"]) < 30:
            w, u = ([d[c, x] for x in ("bfs", "smt-best", "race", "race-20ms")] for d in (wall, cpu))
            body.append([c] + w + [decided[c, "race"], drain[c, "race"]] + u)
    parts += ["### Cost of racing on small problems, ms", table(
        ["case"] + [x + " wall" for x in RACES] + ["race: verdict at", "race: then loser stops in"]
        + [x + " CPU" for x in RACES], body)]

    rows = load(out, "breakdown")
    wall = med(rows)
    solve = med(rows, "solve")
    parts += ["### Fixed costs, ms", table(["step", "wall", "of which Z3 check"], [
        [f"{c}: {m}", v, solve[c, m]] for (c, m), v in wall.items() if c in ("start", "first check")])]
    keys = ["imports", "emit", "parse", "ctx", "unroll", "solve", "total"]
    phase = {k: med(rows, k) for k in keys}
    body = []
    for (c, m), v in wall.items():
        if c not in ("start", "first check"):
            body.append([c, m, v, v - phase["total"][c, m]] + [phase[k][c, m] for k in keys[:-1]])
    parts += ["### Where the time goes, ms", table(["case", "path", "wall", "process start and exit", "import z3",
                                                    "emit", "parse", "context", "unroll", "solve"], body)]

    rows = load(out, "encodings")
    solve, unroll = med(rows, "solve"), med(rows, "unroll")
    cases = list(dict.fromkeys(r["case"] for r in rows))
    names = list(dict.fromkeys(r["method"] for r in rows))
    cost = {k: solve[k] + unroll[k] for k in solve}
    grid = [n for n in names if "p" not in n]
    body = []
    for flag, label in zip("nfsqo", ("narrow width", "functional unrolling", "simplify", "QF_BV solver", "one query for all depths")):
        per = []
        for c in cases:
            logs = []
            for name in grid:
                if flag in name:
                    logs.append(math.log(cost[c, name.replace(flag, "") or "-"] / cost[c, name]))
            per.append(math.exp(statistics.mean(logs)))
        body.append([label, f"{math.exp(statistics.mean(map(math.log, per))):.2f}x"] + [f"{x:.2f}x" for x in per])
    parts += ["### Speedup of unroll+solve from switching one option on, geometric mean over the other options",
              table(["option", "all"] + cases, body)]
    mean = {n: math.exp(statistics.mean(math.log(cost[c, n]) for c in cases)) for n in names}
    order = sorted(names, key=mean.get)
    show = list(dict.fromkeys(order[:6] + [SAME, BEST, "-", "qp", "fsqp", "nfsqp"]))
    parts += ["### Unroll+solve ms by encoding (six best by geometric mean, then references)", table(
        ["encoding", "mean"] + cases, [[f"`{n}`", mean[n]] + [cost[c, n] for c in cases] for n in show])]

    rows = load(out, "second-solver")
    parse, solve = med(rows, "parse"), med(rows, "solve")
    parts += ["### Same SMT-LIB file, one query, ms (parse / solve, process start excluded)", table(
        ["case and encoding", "z3", "bitwuzla"],
        [[c] + [f"{parse[c, s]:.1f} / {solve[c, s]:.1f}" for s in ("z3", "bitwuzla")]
         for c in dict.fromkeys(r["case"] for r in rows)])]
    body = {}
    for r in load(out, "callgrind"):
        body.setdefault(r["case"], {})[r["method"]] = f"{int(r['instructions']) / 1e6:.1f}"
    heads = ["noop", "context", "bfs", "smt", "smt-best"]
    parts += ["### Callgrind, millions of guest instructions", table(
        ["case"] + heads, [[c] + [v.get(h, "") for h in heads] for c, v in body.items()])]
    return "\n".join(parts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--report", action="store_true")
    a = p.parse_args()
    out = TARGET / "quick" if a.quick else HERE / "results"
    out.mkdir(parents=True, exist_ok=True)
    if not a.report:
        build()
        verify()
        hard = resource.getrlimit(resource.RLIMIT_AS)[1]
        resource.setrlimit(resource.RLIMIT_AS, (4 << 30, hard))
        bench(out, a.quick)
    text = report(out)
    print(text)
    if not a.quick:
        readme = HERE / "README.md"
        head, _, rest = readme.read_text().partition("<!-- results -->\n")
        _, _, tail = rest.partition("<!-- /results -->")
        readme.write_text(f"{head}<!-- results -->\n{text}<!-- /results -->{tail}")


if __name__ == "__main__":
    main()
