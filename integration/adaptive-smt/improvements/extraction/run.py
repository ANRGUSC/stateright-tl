"""Build, test and benchmark. `python run.py [--quick | --tests | --bench | --table]`

Writes coverage.csv and results.csv (results-quick.csv with --quick) and prints markdown
tables made from them. A full run or --bench also replaces the timing table in README.md, and
nothing else there. --bench skips the tests, --tests the benchmark, --table only prints.
"""
import csv
import contextlib
import io
import sys
import tempfile

from components import HELD_OUT, HERE, SPECS, coverage, program, types
from generate import BIN, build
import test

sys.path.insert(0, str(HERE.parent))
from measure import FIELDS, Case, measure, medians

QUICK = "--quick" in sys.argv
RESULTS = HERE / ("results-quick.csv" if QUICK else "results.csv")
DEPTH = 4
LIMIT = 20 if QUICK else 30
# inputs per step. The last group is the largest domain for which the proof goes through.
SIZES = {"raft": (12,), "reno": (16,), "rtt": (64,)} if QUICK else {
    "raft": (4, 8, 12, 16), "reno": (4, 16, 64), "rtt": (8, 64, 128)}
HUGE = {"raft": 2**64 - 1, "reno": 2**54, "rtt": 2**29}


def write_coverage():
    rows = []
    for name in SPECS:
        for (typ, method, trait), e in coverage(program(name), SPECS[name][2]).items():
            rows.append(dict(source=SPECS[name][0][0].split("/")[0], type=typ, role="held out" if name in HELD_OUT else "target",
                             method=method, trait=trait, extracted=int(e is None),
                             blocked_by=e.why if e else "", at_line=e.line if e else ""))
    with (HERE / "coverage.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, rows[0])
        w.writeheader()
        w.writerows(rows)


def coverage_table():
    rows = list(csv.DictReader((HERE / "coverage.csv").open()))
    print("\n| Type | Role | Extracted | Rejected: first blocking construct (line) |\n|---|---|---|---|")
    for typ in dict.fromkeys(r["type"] for r in rows):
        mine = [r for r in rows if r["type"] == typ]
        ok = [r["method"] for r in mine if r["extracted"] == "1"]
        bad = [f"{r['method']}: {r['blocked_by']} ({r['at_line']})" for r in mine if r["extracted"] == "0"]
        print(f"| {typ} | {mine[0]['role']} | {len(ok)}/{len(mine)}: {', '.join(ok)} | {'; '.join(bad).replace('|', '/')} |")


def bench():
    def smt(name, n, method, *args, expect="^PASS"):
        return Case(f"{name}-{n}", method, [sys.executable, HERE / "check.py", *args], expect, LIMIT)
    rows = []
    for name, sizes in SIZES.items():
        cases = []
        for n in sizes:
            for d, label in ((0, "BFS fixpoint"), (DEPTH, "BFS depth")):
                cases.append(Case(f"{name}-{n}", label, [BIN, "bfs", name, n, d], "^PASS", LIMIT))
            cases += [smt(name, n, "Z3 BMC depth", "bmc", name, n, DEPTH),
                      smt(name, n, "k-induction", "kind", name, n, 3, expect="^(PASS|UNKNOWN not)"),
                      smt(name, n, "1-induction + invariant", "inv", name, n, 1)]
        n = HUGE[name]
        if not QUICK:
            cases.append(smt(name, n, "Z3 BMC depth", "bmc", name, n, DEPTH))
        cases += [smt(name, n, "1-induction + invariant", "inv", name, n, 1)]
        # Starting Python, parsing and lowering, which every Z3 row includes.
        cases.append(smt(name, sizes[0], "Z3 depth 0", "bmc", name, sizes[0], 0))
        cases += [Case(f"{name}-mutant-{sizes[-1]}", "BFS fixpoint", [BIN, "bfs", name + "_mutant", sizes[-1], 0], "^FAIL", LIMIT),
                  smt(f"{name}-mutant", sizes[-1], "Z3 BMC depth", "bmc", name, sizes[-1], DEPTH, "--mutant", expect="^FAIL")]
        # The machine-wide lock is held for one repetition of one component at a time.
        for rep in range(1 if QUICK else 3):
            k = rep * len(cases) // 3
            with tempfile.NamedTemporaryFile(suffix=".csv") as tmp:
                rows += [r | {"rep": rep} for r in measure(cases[k:] + cases[:k], tmp.name, 1)]
    for method in ("quorum", "honest"):
        with tempfile.NamedTemporaryFile(suffix=".csv") as tmp:
            rows += measure([Case(f"threshold-{method}", "validity, all u64",
                                  [sys.executable, HERE / "check.py", "valid", "threshold", method], "^PASS", LIMIT)],
                            tmp.name, 1 if QUICK else 3)
    with RESULTS.open("w", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        w.writeheader()
        w.writerows(rows)


def results_table():
    rows = list(csv.DictReader(RESULTS.open()))
    for r in rows:
        r["ok"], r["wall_ms"] = int(r["ok"]), float(r["wall_ms"])
    mid = medians(rows)
    methods = list(dict.fromkeys(m for _, m in mid if m not in ("validity, all u64", "Z3 depth 0")))
    print(f"\nMedian wall ms ({RESULTS.name}). BFS depth and Z3 BMC depth are bounded to {DEPTH} events.\n")
    print("| Component-inputs |", " | ".join(methods), "|\n|---|" + "---:|" * len(methods))
    for case in dict.fromkeys(c for c, _ in mid):
        cells = []
        for m in methods:
            if (case, m) not in mid:
                cells.append("")
                continue
            ms, good, tries = mid[case, m]
            out = next((r["output"] for r in rows if (r["case"], r["method"]) == (case, m) and r["ok"]), "")
            note = " ".join(w for w in out.split() if w.startswith("states")) if "BFS" in m else (
                "not proved" if out.startswith("UNKNOWN") else "")
            # A wrong verdict or a crash must not read like a slow run.
            bad = [r["output"] for r in rows if (r["case"], r["method"]) == (case, m) and not r["ok"]]
            slow = all(o == "TIMEOUT" or o.startswith("UNKNOWN") for o in bad)
            cells.append("FAILED" if not slow else f"no answer in {LIMIT} s" if not good else f"{ms:.0f}" + f" ({note})" * bool(note) +
                         f" [{good}/{tries}]" * (good < tries))
        if any(cells):
            print(f"| {case} |", " | ".join(cells), "|")
    print("\nOther: " + ", ".join(f"{c} {m} {v[0]:.0f} ms" if v[0] else f"{c} {m} no answer"
                                  for (c, m), v in mid.items() if m not in methods))
    print(f"\nLargest CPU use by other processes during one run: {max(float(r['foreign_cpu_s']) for r in rows):.1f} s")


def check_table():
    """A wrong verdict must be shown as such, not as a timeout or a time."""
    global RESULTS
    row = dict.fromkeys(FIELDS, "") | dict(case="t-1", method="BFS fixpoint", rep=0, wall_ms=7, foreign_cpu_s=0)
    old = RESULTS
    for good, output, want in ((0, "FAIL 1,0,0", "FAILED"), (0, "TIMEOUT", "no answer"), (1, "PASS states=3", "7 (states=3)")):
        with tempfile.NamedTemporaryFile("w", suffix=".csv", newline="") as f, contextlib.redirect_stdout(io.StringIO()) as out:
            w = csv.DictWriter(f, FIELDS)
            w.writeheader()
            w.writerow(row | dict(ok=good, output=output))
            f.flush()
            RESULTS = HERE / f.name
            try:
                results_table()
            finally:
                RESULTS = old
        assert f"| t-1 | {want}" in out.getvalue(), out.getvalue()


def update_readme():
    with contextlib.redirect_stdout(io.StringIO()) as out:
        results_table()
    path = HERE / "README.md"
    head, rest = path.read_text().split("<!-- timings -->\n")
    _, tail = rest.split("<!-- end timings -->\n")
    path.write_text(f"{head}<!-- timings -->\n{out.getvalue().strip()}\n<!-- end timings -->\n{tail}")


if __name__ == "__main__":
    if "--table" not in sys.argv:
        write_coverage()
        if "--bench" in sys.argv:
            build(test.synthetic())
        else:
            check_table()
            test.main()
        if "--tests" in sys.argv:
            sys.exit()
        bench()
        if not QUICK:
            update_readme()
    coverage_table()
    results_table()
