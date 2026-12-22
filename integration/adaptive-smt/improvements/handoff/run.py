"""Builds everything, runs the tests, takes the measurements and prints the tables.

    python3 run.py [--quick] [--no-abc] [--tables-only]
"""
import argparse
import csv
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[3] / "target/handoff"
ABC_REV = "974660cebca7d71f57cfdc45039bcd4f4e3be6c7"
sys.path.insert(0, str(HERE.parent))


def ensure_venv():
    """Re-executes inside target/handoff/venv when the pinned packages are missing."""
    if all(importlib.util.find_spec(m) for m in ("z3", "numpy", "yowasp_yosys", "tree_sitter_rust")):
        return
    venv = CACHE / "venv"
    if Path(sys.prefix) == venv:
        sys.exit("packages missing from " + str(venv))
    subprocess.run([sys.executable, "-m", "venv", venv], check=True)
    subprocess.run([venv / "bin/pip", "install", "-q", "-r", HERE / "requirements.txt"], check=True)
    os.execv(venv / "bin/python", [venv / "bin/python", __file__, *sys.argv[1:]])


def build(with_abc):
    sys.path.insert(0, str(HERE.parents[1] / "extraction"))
    import run as extraction            # extraction/run.py. This file is __main__.
    extraction.build()                  # also writes methods.rs, which our crate includes
    subprocess.run(["cargo", "build", "-j2", "--release", "--locked", "--target-dir", CACHE / "cargo"], cwd=HERE,
                   env=dict(os.environ, EXTRACTED_METHODS=str(extraction.SOURCE / "methods.rs")), check=True)
    if with_abc and not (CACHE / "abc/abc").exists():
        print("building ABC once, this takes 10 minutes or more", flush=True)
        d = CACHE / "abc"
        for cmd in (["init", "-q", d], ["-C", d, "fetch", "-q", "--depth=1",
                                         "https://github.com/berkeley-abc/abc", ABC_REV],
                    ["-C", d, "checkout", "-q", "FETCH_HEAD"]):
            subprocess.run(["git", *cmd], check=True)
        subprocess.run(["make", "-j2", "ABC_USE_NO_READLINE=1", "ABC_USE_NO_PTHREADS=1", "OPTFLAGS=-O2", "abc"],
                       cwd=d, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


# ---- cells -----------------------------------------------------------------
def frontier_cells(quick):
    import frontier as F
    from measure import Case
    cells = ([("allocation", 8, 8), ("raft", 512, 6)] if quick else
             [("allocation", 10, 10), ("allocation", 13, 13), ("queue", 10, 12), ("raft", 2048, 6), ("reno", 2048, 6)])
    for name, n, d in cells:
        scope, label = (name, n, d, False), f"{name} n={n} D={d}"
        cases = [Case(label, "BFS to D", F.native("bfs", scope, d), "^PASS"),
                 Case(label, "layered BFS to D", F.native("layered", scope, d), "^PASS"),
                 Case(label, "BFS fixpoint", F.native("bfs", scope), "^PASS")]
        def add(method, *extra):
            title = " ".join([method, *(f"k={x}" for x in extra[1:])])
            cases.append(Case(label, title, [sys.executable, HERE / "frontier.py", name, n, d, "--method", method,
                                             *extra], '"result": "(BOUNDED_SAFE|SAFE_UNBOUNDED)"', 30))
        add("race")
        for k in range(3 if quick else 4):
            for method in ["or"] if k == 0 else ["or", "table", "box"]:
                add(method, "--k", k)
        add("visited-table", "--k", 2)
        yield cases


def hw_case(label, task, design, n, w, method, expect, seconds, extra):
    from measure import Case
    if method == "pdr":         # called directly, so ABC does not pay for Python and Z3 start-up
        import hw
        sets = {k: int(v) for k, v in (x.split("=") for x in extra if "=" in x)}
        return Case(label, method, hw.abc_command(hw.build(design, n, w, 0, **sets)[1], seconds),
                    "Property proved", seconds + 5)
    return Case(label, method, [sys.executable, HERE / "hw.py", task, design, n, w, "--method", method,
                                "--timeout-ms", seconds * 1000, *extra], expect, seconds)


def prove_cells(quick, abc):
    methods = ["plain", "raw", "cubes", "spacer", "spacer-bits"] + ["pdr"] * abc
    if quick:
        cells = [("fifo", 4, 8), ("arbiter", 4, 8), ("pipe", 2, 8), ("credit", 4, 8)]
    else:
        cells = [("fifo", 4, 32), ("fifo", 8, 32), ("fifo", 16, 32), ("arbiter", 4, 32), ("arbiter", 32, 32),
                 ("arbiter", 8, 32, "STALL=0"), ("arbiter", 8, 32, "STALL=0", "BL=16"),
                 ("pipe", 2, 32), ("pipe", 4, 32), ("pipe", 8, 32), ("credit", 4, 32),
                 ("fifo", 8, 1), ("fifo", 8, 8), ("fifo", 8, 128), ("fifo", 16, 1), ("pipe", 4, 4), ("pipe", 8, 4)]
    for design, n, w, *sets in cells:
        extra = [x for s in sets for x in ("--set", s)]
        yield [hw_case(" ".join([design, f"N={n}", f"W={w}", *sets]), "prove", design, n, w, m, "^PROVED",
                       5 if quick else 30, extra) for m in methods]


def bmc_cells(quick):
    cells = ([("fifo", 4, 8, 8, True), ("arbiter", 4, 8, 10, False)] if quick else
             [("fifo", 8, 32, 10, False), ("arbiter", 8, 32, 20, False), ("pipe", 4, 16, 8, False),
              ("fifo", 8, 32, 12, True), ("arbiter", 8, 32, 12, True), ("pipe", 6, 32, 12, True)])
    for design, n, w, depth, bug in cells:
        label = f"{design} N={n} W={w} D={depth}" + (" buggy" if bug else "")
        yield [hw_case(label, "bmc", design, n, w, m, "^VIOLATION" if bug else "^BOUNDED_SAFE", 60,
                       ["--depth", depth] + ["--bug"] * bug) for m in ("plain", "raw", "cubes")]


def collect(groups, path, reps):
    """One lock hold per group. A run that fails the first time is not repeated."""
    from measure import FIELDS, measure
    rows, part = [], CACHE / "part.csv"
    for cases in groups:
        first = measure(cases, part, 1)
        good = [c for c, r in zip(cases, first) if r["ok"]]
        rows += first
        if reps > 1 and good:
            rows += [dict(r, rep=r["rep"] + 1) for r in measure(good, part, reps - 1)]
        print(".", end="", flush=True)
    print()
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        w.writeheader()
        w.writerows(rows)


# ---- tables ----------------------------------------------------------------
def outcome(row):
    out = row["output"]
    if out == "TIMEOUT":
        return "timeout"
    if m := re.search(r"UNDECIDED (k=\d+)", out):
        return f"open at {m[1]}"
    if out.startswith("UNDECIDED") or "Property UNDECIDED" in out or '"UNKNOWN"' in out:
        return "timeout"
    return "crash" if not out else "FAILED"


def table(path):
    from measure import medians
    with open(path) as f:
        rows = [dict(r, ok=int(r["ok"]), wall_ms=float(r["wall_ms"])) for r in csv.DictReader(f)]
    med, methods, cases, last = medians(rows), [], [], {}
    for r in rows:
        last[r["case"], r["method"]] = r
        if r["method"] not in methods:
            methods.append(r["method"])
        if r["case"] not in cases:
            cases.append(r["case"])
    def cell(c, m):
        if (c, m) not in med:
            return ""
        value, good, tries = med[c, m]
        if value is None:
            return outcome(last[c, m])
        k = re.search(r"^PROVED (k=\d+)", last[c, m]["output"])
        return f"{value:.0f}" + (f" ({k[1]})" if k else "") + (f" [{good}/{tries} ok]" if good < tries else "")
    lines = ["| ms, median | " + " | ".join(methods) + " |", "|---" + "|---:" * len(methods) + "|"]
    lines += [f"| {c} | " + " | ".join(cell(c, m) for m in methods) + " |" for c in cases]
    return "\n".join(lines), last


def costs(last):
    lines = ["| Design | Lemma | Control states | Clauses | Explore ms | Derive ms | Certify ms |",
             "|---|---|---:|---:|---:|---:|---:|"]
    for (case, method), r in last.items():
        m = re.search(r"states=(\d+) of=2\^(\d+) clauses=(\d+) explore_ms=(\d+) derive_ms=(\d+) certify_ms=(\d+)",
                      r["output"])
        if m:
            s, b, c, e, d, y = m.groups()
            lines.append(f"| {case} | {method} | {s} of 2^{b} | {c if method == 'cubes' else 'list'} | {e} | {d} | {y} |")
    return "\n".join(lines)


def head_to_head(suffix):
    """Counts computed from the CSVs, so the prose never has to be trusted for them."""
    from measure import medians
    def load(name):
        with open(HERE / f"{name}{suffix}.csv") as f:
            rows = [dict(r, ok=int(r["ok"]), wall_ms=float(r["wall_ms"])) for r in csv.DictReader(f)]
        # A hand-off that BFS finished alone is not evidence for handing off.
        solo = {(r["case"], r["method"]) for r in rows if '"by": "bfs"' in r["output"]}
        # A median over survivors is not comparable, so any failure disqualifies the cell.
        med = {k: v[0] for k, v in medians(rows).items() if v[1] == v[2]}
        return list(dict.fromkeys(r["case"] for r in rows)), med, solo
    def best(med, case, methods):
        return min((med[case, m] for m in methods if (case, m) in med), default=float("inf"))
    def names(xs):
        return f"{len(xs)}" + (f" ({'; '.join(xs)})" if xs else "")
    out = []
    cases, med, solo = load("frontier")
    single = ("BFS to D", "layered BFS to D", "or k=0")
    handed = {c: [m for x, m in med if x == c and "k=" in m and m != "or k=0" and (c, m) not in solo] for c in cases}
    out.append(f"* Of {len(cases)} hand-off cells, cells where some hand-off beats the best single engine: "
               + names([c for c in cases if best(med, c, handed[c]) < best(med, c, single)]))
    out.append("* Cells where some hand-off beats SMT from scratch: "
               + names([c for c in cases if best(med, c, handed[c]) < best(med, c, ["or k=0"])]))
    cases, med, _ = load("prove")
    lemma, inf = ("raw", "cubes"), float("inf")
    pdr = [m for m in ("spacer", "spacer-bits", "pdr") if any((c, m) in med for c in cases)]
    out.append(f"* Of {len(cases)} proof cells, plain k-induction proves " + names(
        [c for c in cases if (c, "plain") in med]) + ". Adding the lemma proves " + str(
        sum(best(med, c, lemma) < inf for c in cases)))
    out.append(f"* Lemma faster than every PDR run ({', '.join(pdr)}): " + names(
        [c for c in cases if best(med, c, lemma) < best(med, c, pdr)]))
    out.append("* Some PDR faster than the lemma: " + names(
        [c for c in cases if best(med, c, pdr) < best(med, c, lemma)]))
    cases, med, _ = load("bmc")
    out.append(f"* Of {len(cases)} bounded cells, the lemma speeds up: " + names(
        [c for c in cases if best(med, c, lemma) < best(med, c, ["plain"])]))
    return out


def report(suffix):
    out = ["### Head to head, computed from the CSVs", "", *head_to_head(suffix), ""]
    for name, title in (("frontier", "A. Frontier hand-off"), ("prove", "B1. Unbounded proof"),
                        ("bmc", "B2. Bounded check from reset")):
        text, last = table(HERE / f"{name}{suffix}.csv")
        out += [f"### {title}", "", text, ""]
        if name == "prove":
            out += ["Lemma cost inside those totals (last run):", "", costs(last), ""]
    from measure import contention
    rows = []
    for name in ("frontier", "prove", "bmc"):
        with open(HERE / f"{name}{suffix}.csv") as f:
            rows += csv.DictReader(f)
    return "\n".join(out + [contention(rows)])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--quick", action="store_true")
    p.add_argument("--no-abc", action="store_true", help="skip the ABC PDR comparison and its long build")
    p.add_argument("--tables-only", action="store_true")
    a = p.parse_args()
    suffix = "-quick" if a.quick else ""
    if not a.tables_only:
        ensure_venv()
        CACHE.mkdir(parents=True, exist_ok=True)
        os.chdir(CACHE)                 # ABC drops a history file where it runs
        build(not a.no_abc)
        subprocess.run([sys.executable, HERE / "test.py", *(["--quick"] if a.quick else [])], check=True)
        import hw
        prove = list(prove_cells(a.quick, not a.no_abc and hw.ABC.exists()))
        bmc = list(bmc_cells(a.quick))
        for group in prove + bmc:       # compile the RTL outside the timed runs
            cmd = group[0].cmd
            sets = dict(x.split("=") for x in cmd if re.match(r"[A-Z]+=\d+$", str(x)))
            hw.build(cmd[3], cmd[4], cmd[5], int("--bug" in cmd), **{k: int(v) for k, v in sets.items()})
        reps = 1 if a.quick else 3
        collect(frontier_cells(a.quick), HERE / f"frontier{suffix}.csv", 1 if a.quick else 5)
        collect(prove, HERE / f"prove{suffix}.csv", reps)
        collect(bmc, HERE / f"bmc{suffix}.csv", reps)
    text = report(suffix)
    print(text)
    if not a.quick:             # the quick run never touches the README
        page = (HERE / "README.md").read_text()
        head, rest = page.split("<!-- results:begin -->")
        _, tail = rest.split("<!-- results:end -->")
        (HERE / "README.md").write_text(f"{head}<!-- results:begin -->\n{text}\n<!-- results:end -->{tail}")


if __name__ == "__main__":
    main()
