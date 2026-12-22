"""Explicit-state baselines for the published SMT speedups. See README.md.

    python3 run.py --checkout ../malachite          # everything, and rewrites the README tables
    python3 run.py --checkout ../malachite --quick  # checks and small cells
    python3 run.py --report results.csv             # tables only
"""
import argparse
import contextlib
import csv
import io
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
DEMO = Path("integration/adaptive-smt")
WORK = ROOT / "target/baseline"
OLD = WORK / "old"
# Parent of 38688b5, which stopped copying a path for every duplicate successor.
BEFORE_FIX = "6517f41"
BEGIN, END = "<!-- begin generated -->", "<!-- end generated -->"
sys.path.insert(0, str(HERE.parent))
from measure import Case, FIELDS, instructions, measure, medians  # noqa: E402

EXTRACTED = ("raft", "reno")
SYMMETRIC = ("ack", "allocation", "lock", "malachite")
METHODS = {
    "old": "published, before path fix", "tagged": "published", "tagged-t4": "published, 4 threads",
    "bounded": "depth-free, bounded", "fixpoint": "depth-free, fixpoint",
    "fixpoint-t4": "fixpoint, 4 threads", "direct": "flat state, fixpoint", "sym-bounded": "symmetric, bounded",
    "sym-fixpoint": "symmetric, fixpoint", "smt": "SMT, bounded"}
ONE_THREAD = ("tagged", "bounded", "fixpoint", "direct", "sym-bounded", "sym-fixpoint")
# model: cells from the published tables, then larger or deeper ones. Sizes rise.
CELLS = {
    "ack": (["4/4", "14/14"], ["16/16", "16/32"]),
    "allocation": (["4/4", "10/10"], ["12/12"]),
    "queue": (["3/4", "9/11"], ["7/9", "8/10", "10/12", "11/13"]),
    "monitor": (["3/4", "8/10"], ["5/7", "6/8", "7/9", "9/11"]),
    "lock": (["4/4", "16/32"], []),
    "malachite": (["4/4", "10/10", "12/12"], []),
    "raft": (["8/6", "1024/6", "2048/6"], ["2048/16", "4096/6", "8192/6"]),
    "reno": (["8/6", "1024/6", "2048/6"], ["2048/16", "4096/6", "8192/6"])}
QUICK = {"ack": ["4/4"], "allocation": ["4/4"], "queue": ["7/9"], "monitor": ["6/8"],
         "lock": ["4/4"], "malachite": ["4/4"], "raft": ["1024/6"], "reno": ["1024/6"]}
CALLGRIND = {("raft", "2048/6"), ("reno", "2048/6"), ("queue", "9/11")}


def sh(*cmd, **kw):
    subprocess.run(list(map(str, cmd)), check=True, **kw)


def build(checkout):
    WORK.mkdir(parents=True, exist_ok=True)
    link = WORK / "malachite"
    link.unlink(missing_ok=True)
    link.symlink_to(checkout.resolve())
    if not (OLD / "Cargo.toml").exists():
        OLD.mkdir(exist_ok=True)
        tar = subprocess.check_output(["git", "archive", BEFORE_FIX], cwd=ROOT)
        sh("tar", "-x", "-C", OLD, input=tar)
    # The published programs, by their own build functions. The older tree
    # differs in src/checker/bfs.rs. Separate processes, since both use `run`.
    for tree in (ROOT, OLD):
        for folder, code in (
                ("engine", "import hybrid, pathlib; hybrid.build(pathlib.Path(sys.argv[2]))"),
                ("extraction", "import run; run.build()")):
            sh(sys.executable, "-c", "import sys; sys.path.insert(0, sys.argv[1]); " + code,
               tree / DEMO / folder, checkout.resolve())
        if tree == ROOT:
            (OLD / "target/adaptive").mkdir(parents=True, exist_ok=True)
            upstream = OLD / "target/adaptive/upstream"
            if not upstream.exists():
                upstream.symlink_to(ROOT / "target/adaptive/upstream")
    for profile in ("release", "checked"):
        sh("cargo", "build", "-j2", "--locked", "--profile", profile,
           "--target-dir", WORK / "build", cwd=HERE)


def binary(model):
    # The tally keeps the debug assertions it was published with.
    return WORK / "build" / ("checked" if model == "malachite" else "release") / "adaptive-baseline"


def command(model, size, method):
    n, d = size.split("/")
    if method in ("old", "tagged"):
        tree = OLD if method == "old" else ROOT
        if model == "malachite":
            return [tree / "target/malachite/tally-smt/target/release/tally", "scale", n, d]
        name = "native-slices" if model in EXTRACTED else "adaptive-demo"
        return [tree / "target/adaptive/release" / name, "bfs", model, n, d, 0]
    if method == "smt":
        if model == "malachite":
            return [sys.executable, ROOT / DEMO / "examples/malachite/scale_smt.py", n, d, "incremental"]
        scope = json.dumps([model, int(n), int(d), False])
        if model in EXTRACTED:
            return [sys.executable, ROOT / DEMO / "extraction/run.py", "_worker", scope]
        return [sys.executable, ROOT / DEMO / "engine/hybrid.py", "_worker", scope, 8000]
    threads = 4 if method.endswith("-t4") else 1
    return [binary(model), method.removesuffix("-t4"), model, n, d, 0, threads]


def cases(model, size, published):
    d = size.split("/")[1]
    methods = [m for m in METHODS
               if (published or m not in ("old", "tagged", "tagged-t4"))
               and (model in SYMMETRIC or not m.startswith("sym-"))
               and (model in EXTRACTED or m != "direct")]
    # A partial depth, UNKNOWN or a violation does not count as success.
    expect = {m: r"^(result=)?PASS " for m in methods}
    expect["smt"] = (rf'"result": "UNSAT", "completed": {d},' if model == "malachite"
                     else rf"^PASS {d}$")
    return [Case(f"{model} {size}", m, command(model, size, m), expect[m]) for m in methods]


def benchmark(path, quick, reps):
    rows = []
    for model, (published, extra) in CELLS.items():
        for size in QUICK[model] if quick else published + extra:
            cell = cases(model, size, size in published or quick)
            # One lock hold per cell. measure() rewrites its file each time.
            rows += measure(cell, WORK / "cell.csv", reps)
            if not quick and (model, size) in CALLGRIND:
                for c in cell:
                    if c.method in ("tagged", "fixpoint", "direct", "smt"):
                        count = instructions(c)
                        rows.append({**dict.fromkeys(FIELDS, ""), "case": c.case, "method": c.method,
                                     "rep": "callgrind", "ok": int(count != ""), "instructions": count})
            print("measured", model, size, flush=True)
            with path.open("w", newline="") as f:
                w = csv.DictWriter(f, FIELDS)
                w.writeheader()
                w.writerows(rows)


def published_speedups():
    """BFS / SMT medians of the published raw data."""
    times = {}
    folder = ROOT / DEMO / "benchmarks"
    for file, n, mode, wall in (("adaptive.csv", "n", "mode", "wall_s"),
                                ("extracted.csv", "size", "mode", "wall_ms"),
                                ("malachite/scale-results.csv", "validators", "mode", "wall_s")):
        for r in csv.DictReader((folder / file).open()):
            cell = f"{r.get('model', 'malachite')} {r[n]}/{r['depth']}"
            method = {"explicit": "bfs", "incremental": "smt"}.get(r[mode], r[mode])
            times.setdefault((file, cell), {}).setdefault(method, []).append(float(r[wall]))
    return {cell: statistics.median(t["bfs"]) / statistics.median(t["smt"])
            for (_, cell), t in times.items()}


def table(head, rows):
    print("\n| " + " | ".join(head) + " |\n|" + "---|" * 2 + "---:|" * (len(head) - 2))
    for r in rows:
        print("| " + " | ".join(r) + " |")


def report(path):
    rows = list(csv.DictReader(path.open()))
    for r in rows:
        r["ok"] = int(r["ok"])
        r["wall_ms"] = float(r["wall_ms"] or 0)
    med = medians(rows)
    foreign = statistics.median(float(r["foreign_cpu_s"]) / (r["wall_ms"] / 1e3)
                                for r in rows if r["rep"] != "callgrind")
    reps = max(n for _, _, n in med.values())
    count = {}
    for r in rows:
        if r["ok"] and (m := re.search(r"states=(\d+).*?(?:transitions|generated_states)=(\d+)", r["output"])):
            count[r["case"], r["method"]] = f"{int(m[1]):,}", f"{int(m[2]):,}"
        elif r["ok"] and (m := re.search(r"^PASS (\d+)$", r["output"])) and r["method"] != "smt":
            count[r["case"], r["method"]] = f"{int(m[1]):,}", ""
    order = sorted({c for c, _ in med}, key=lambda c: (
        list(CELLS).index(c.split()[0]), *map(int, c.split()[1].split("/"))))
    print(f"Medians of up to {reps} runs. Foreign load during a run: median {foreign:.1f} CPUs.")

    def ms(c, m):
        v, ok, n = med.get((c, m), (None, 0, 0))
        return "" if not n else "failed" if v is None else f"{v:,.1f}" + ("" if ok == n else f" ({ok}/{n})")
    table(["Model", "Size/D", *METHODS.values()],
          [[*c.split(), *(ms(c, m) for m in METHODS)] for c in order])

    def states(c, *methods):
        return [count.get((c, m), ("", ""))[i] for m in methods for i in (0, 1)]
    table(["Model", "Size/D", "Published states", "Bounded states", "Bounded transitions",
           "Fixpoint states", "Fixpoint transitions", "Symmetric states", "Symmetric transitions"],
          [[*c.split(), states(c, "tagged")[0], *states(c, "bounded", "fixpoint", "sym-fixpoint")]
           for c in order])

    was, wins, speed = published_speedups(), {}, []
    for c in order:
        smt = med[c, "smt"][0]
        def best(methods):
            # Failed everywhere counts as slower than any SMT answer, not as a missing cell.
            return min(((med[c, m][0], m) for m in methods if med.get((c, m), (None,))[0]),
                       default=(float("inf"), None))
        one, four = best(ONE_THREAD), best([*ONE_THREAD, "fixpoint-t4", "tagged-t4"])
        tagged = med.get((c, "tagged"), (None,))[0]
        ratio = (lambda t: "SMT failed" if not smt else "" if t is None else
                 "no explicit answer" if t == float("inf") else f"{t / smt:.2f}x")
        speed.append([*c.split(), f"{was[c]:.2f}x" if c in was else "", ratio(tagged), ratio(one[0]),
                      METHODS.get(one[1], ""), ratio(four[0]), METHODS.get(four[1], "")])
        if smt:
            model, size = c.split()
            wins.setdefault(model, []).append((size, one[0] > smt, four[0] > smt))
    table(["Model", "Size/D", "Published speedup", "Remeasured, published BFS", "Against best on 1 thread",
           "which is", "Against best on up to 4 threads", "which is"], speed)
    table(["Model", "Cells measured", "SMT beats every 1-thread variant at", "SMT beats every variant at"],
          [[m, ", ".join(s for s, _, _ in v), ", ".join(s for s, a, _ in v if a) or "none",
            ", ".join(s for s, _, b in v if b) or "none"] for m, v in wins.items()])
    grind = [r for r in rows if r["rep"] == "callgrind"]
    if grind:
        table(["Cell", "Method", "Callgrind guest instructions (millions)"],
              [[r["case"], METHODS[r["method"]], f"{int(r['instructions'] or 0) / 1e6:,.0f}"] for r in grind])


def check_report():
    """Failures of either engine must be named, and must neither crash the report nor vanish."""
    base = dict.fromkeys(FIELDS, "") | dict(case="queue 7/9", rep=0, foreign_cpu_s=0, wall_ms=5)
    for explicit, smt, want in ((0, 1, "no explicit answer"), (1, 0, "SMT failed"), (1, 1, "1.00x")):
        path, out = WORK / "check.csv", io.StringIO()
        with path.open("w", newline="") as f:
            w = csv.DictWriter(f, FIELDS)
            w.writeheader()
            w.writerows([base | dict(method="fixpoint", ok=explicit), base | dict(method="smt", ok=smt)])
        with contextlib.redirect_stdout(out):
            report(path)
        assert want in out.getvalue() and ("failed" in out.getvalue()) == (not (explicit and smt)), out.getvalue()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--checkout", type=Path, default=ROOT.parent / "malachite")
    p.add_argument("--quick", action="store_true")
    p.add_argument("--reps", type=int, default=3)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    if args.report:
        return report(args.report)
    os.environ.pop("RUSTFLAGS", None)
    build(args.checkout)
    check_report()
    sh(binary(""), "verify")
    path = HERE / ("quick.csv" if args.quick else "results.csv")
    benchmark(path, args.quick, args.reps)
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        report(path)
    print(out.getvalue())
    if not args.quick:
        readme = HERE / "README.md"
        head, rest = readme.read_text().split(BEGIN)
        readme.write_text(head + BEGIN + "\n" + out.getvalue().strip() + "\n" + END + rest.split(END)[1])


if __name__ == "__main__":
    main()
