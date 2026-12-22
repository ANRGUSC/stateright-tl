"""Build, test and benchmark. `python run.py [--quick | --tests | --bench | --table]`

A full run writes results.csv and replaces the results block of README.md. --quick runs smaller tests and
one repetition of a few cases, writes results-quick.csv and leaves the README alone.
"""
import contextlib
import csv
import io
import re
import statistics
import sys
import tempfile

from model import HERE, binary, build
from measure import FIELDS, Case, measure

QUICK = "--quick" in sys.argv
RESULTS = HERE / ("results-quick.csv" if QUICK else "results.csv")
REPS = 1 if QUICK else 3
LIMIT = 60
FOLLOWERS = (1, 2) if QUICK else (1, 2, 3, 4)
BOUNDS = {1: (4,), 2: (3,)} if QUICK else {1: (4, 8, 16, 32), 2: (2, 4, 8, 12), 3: (2, 3, 4, 5), 4: (1, 2, 3, 4)}
CONTRACT_BOUNDS = (4,) if QUICK else (4, 8, 12)
DEPTH = 3  # the shortest trace of the follower mutant
# method: (script and mode, arguments after F, expected verdict, largest F, what a verdict covers)
SMT = {
    "Z3 start-up (BMC depth 0)": ("smt.py", "bmc", [0], 4, "nothing"),
    "monolithic induction + invariant": ("smt.py", "inv", [], 4, "unbounded, 64-bit"),
    "monolithic, the same bit-blasted": ("smt.py", "inv", ["--bv"], 2, "unbounded, 64-bit"),
    "monolithic k-induction, k<=3": ("smt.py", "kind", [3], 4, "unbounded, 64-bit"),
    "mixed A: induction per control vector": ("smt.py", "ctl-inv", [], 4, "unbounded, 64-bit"),
    "mixed B: Z3 contract + explicit cluster": ("compose.py", "smt", [], 4, "unbounded, 64-bit"),
    f"monolithic BMC, depth {DEPTH}": ("smt.py", "bmc", [DEPTH], 4, f"{DEPTH} events, 64-bit"),
    f"mixed A: BMC over control, depth {DEPTH}": ("smt.py", "ctl-bmc", [DEPTH], 3, f"{DEPTH} events, 64-bit"),
}
MUTANT_METHODS = [f"monolithic BMC, depth {DEPTH}", f"mixed A: BMC over control, depth {DEPTH}",
                  "mixed B: Z3 contract + explicit cluster"]
BFS, CONTRACT = "explicit BFS, indexes<=", "explicit contract + explicit cluster, indexes<="


def cases(f):
    out = []
    for name, (script, mode, args, top, _) in SMT.items():
        if f <= top and not (QUICK and "--bv" in args):
            out.append(Case(f"F={f}", name, [sys.executable, HERE / script, mode, f, *args], "^(PASS|UNKNOWN)", LIMIT))
    out += [Case(f"F={f}", f"{BFS}{n}", [binary(), "bfs", f, n], "^PASS", LIMIT) for n in BOUNDS[f]]
    out += [Case(f"F={f}", f"{CONTRACT}{n}", [sys.executable, HERE / "compose.py", "native", f, n], "^PASS", LIMIT)
            for n in CONTRACT_BOUNDS]
    for mutant in ("follower", "commit") if f in (1, 3) else ():
        case, option = f"F={f} {mutant} mutant", f"--mutant={mutant}"
        for name in MUTANT_METHODS:
            script, mode, args = SMT[name][:3]
            out.append(Case(case, name, [sys.executable, HERE / script, mode, f, *args, option], "^FAIL", LIMIT))
        out += [Case(case, f"{BFS}3", [binary(mutant), "bfs", f, 3], "^FAIL", LIMIT),
                Case(case, f"{CONTRACT}4", [sys.executable, HERE / "compose.py", "native", f, 4, option], "^FAIL", LIMIT)]
    return out


def bench():
    rows, hopeless = [], set()  # a case without a verdict in time is not repeated
    for rep in range(REPS):
        for f in FOLLOWERS:  # the machine-wide lock is released between groups
            todo = [c for c in cases(f) if (c.case, c.method) not in hopeless]
            k = rep * len(todo) // REPS
            with tempfile.NamedTemporaryFile(suffix=".csv") as tmp:
                rows += [r | {"rep": rep} for r in measure(todo[k:] + todo[:k], tmp.name, 1)]
            hopeless |= {(r["case"], r["method"]) for r in rows if not decided(r) and "inductive" not in r["output"]}
    with RESULTS.open("w", newline="") as out:
        w = csv.DictWriter(out, FIELDS)
        w.writeheader()
        w.writerows(rows)


def load():
    groups = {}
    for r in csv.DictReader(RESULTS.open()):
        groups.setdefault((r["case"], r["method"]), []).append(r)
    return groups


def decided(r):
    return str(r["ok"]) == "1" and not r["output"].startswith("UNKNOWN")


def cell(rows):
    """Median wall time of the runs with a verdict. Anything else is named, never timed as a success."""
    good = [r for r in rows if decided(r)]
    note = f" [{len(good)}/{len(rows)}]" * (len(good) < len(rows))
    if good:
        return f"{statistics.median(float(r['wall_ms']) for r in good):.0f}{note}"
    out = rows[0]["output"]
    if "inductive" in out:
        return f"not proved, {statistics.median(float(r['wall_ms']) for r in rows):.0f}"
    return "no verdict: " + ("time limit" if "TIMEOUT" in out or "timeout" in out or "canceled" in out else
                             "more than 10M states" if "UNKNOWN: more than" in out else "error, see CSV")


def fact(rows, pattern):
    found = re.search(pattern, rows[0]["output"])
    return found[1] if found else ""


def table():
    g = load()
    clusters = [c for c in dict.fromkeys(c for c, _ in g) if "mutant" not in c]
    print(f"Median wall ms of {max(map(len, g.values()))} runs, whole process, limit {LIMIT} s ({RESULTS.name}).\n")
    print("| Z3 method | Verdict covers |", " | ".join(clusters), "|\n|---|---|" + "---:|" * len(clusters))
    for name, (*_, covers) in SMT.items():
        row = [cell(g[c, name]) if (c, name) in g else "not run" for c in clusters]
        if any(x != "not run" for x in row):
            print(f"| {name} | {covers} |", " | ".join(row), "|")
    print("\nZ3 time alone, in ms, with the number of queries:\n")
    print("| Z3 method |", " | ".join(clusters), "|\n|---|" + "---:|" * len(clusters))
    for name in list(SMT)[1:]:
        row = [f"{fact(g[c, name], r'solver_ms=([0-9]+)')} ({fact(g[c, name], r'queries=([0-9]+)')})"
               if (c, name) in g and "queries=" in g[c, name][0]["output"] else "" for c in clusters]
        if any(row):
            print(f"| {name} |", " | ".join(row), "|")
    print("\nExplicit methods. Verdicts are unbounded in length, for indexes up to the bound only.\n")
    print("| Followers | Indexes up to | BFS ms | BFS states | Contract + cluster ms | Abstract cluster states |\n" + "|---:" * 6 + "|")
    for c in clusters:
        for n in sorted({int(m.split("<=")[1]) for d, m in g if d == c and "<=" in m and "indexes" in m}):
            a, b = g.get((c, f"{BFS}{n}")), g.get((c, f"{CONTRACT}{n}"))
            print(f"| {c[2:]} | {n} | {cell(a) if a else ''} | {fact(a, r' states=([0-9]+)') if a else ''} | "
                  f"{cell(b) if b else ''} | {fact(b, r'abstract_states=([0-9]+)') if b else ''} |")
    broken = [c for c in dict.fromkeys(c for c, _ in g) if "mutant" in c]
    if broken:
        print("\nTime to a natively replayed counterexample, ms:\n")
        print("| Method |", " | ".join(broken), "|\n|---|" + "---:|" * len(broken))
        for m in dict.fromkeys(m for c, m in g if c in broken):
            print(f"| {m} |", " | ".join(cell(g[c, m]) if (c, m) in g else "" for c in broken), "|")
    print("\nLargest CPU use by other processes during one run: "
          f"{max(float(r['foreign_cpu_s']) for rows in g.values() for r in rows):.1f} s.")


def update_readme():
    with contextlib.redirect_stdout(io.StringIO()) as out:
        table()
    path = HERE / "README.md"
    head, rest = path.read_text().split("<!-- results -->\n")
    tail = rest.split("<!-- end results -->\n")[1]
    path.write_text(f"{head}<!-- results -->\n{out.getvalue().strip()}\n<!-- end results -->\n{tail}")


if __name__ == "__main__":
    if "--table" not in sys.argv:
        if "--bench" in sys.argv:
            build()
        else:
            import checks
            checks.main()
        if "--tests" in sys.argv:
            sys.exit()
        bench()
        if not QUICK:
            update_readme()
    table()
