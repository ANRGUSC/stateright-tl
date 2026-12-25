"""Run from the repository root via run.sh. Only modifies disposable copies.

Engines: kernel (this checkout), base (the last revision before the kernel) and
lasso. RUNS sets the repetitions, which interleave the engines. Every engine
answers 27 queries per model on the same graph.
"""
from pathlib import Path
from statistics import median
import csv
import os
import subprocess as sp
import sys

BASE = os.environ.get("BASE") or "745fecb263f17a43e65a6902ce5256d5dda312f0"
RUNS = int(os.environ.get("RUNS", 5))
LARGE_RUNS = int(os.environ.get("LARGE_RUNS", 3))
repo = Path.cwd()
tmp = Path(sys.argv[1]).resolve()
results = Path("results").resolve()
here = repo / "integration/lasso"
export = (here / "export.rs").read_text()
lean = tmp / "Lasso/.lake/build/bin/compareGraphs"
bad = []

if sp.run(["git", "cat-file", "-e", BASE], stderr=sp.DEVNULL).returncode:
    sp.run(["git", "fetch", "-q", "--depth=1", "origin", BASE], check=True)
roots = {}
for engine, rev in [("kernel", "HEAD"), ("base", BASE)]:
    roots[engine] = tmp / engine
    roots[engine].mkdir()
    sp.run(["git", "archive", "--format=tar", "-o", tmp / "src.tar", rev], check=True)
    sp.run(["tar", "xf", tmp / "src.tar", "-C", roots[engine]], check=True)


def once(name, engine, command, graph):
    log = results / f"{name}.{engine}.log"
    peak = results / f"{name}.{engine}.KiB"
    env = os.environ | {"GRAPH": str(graph)}
    with log.open("w") as out:
        status = sp.run(["/usr/bin/time", "-f", "%M", "-o", peak, "timeout", "1500", *command],
                        stdout=out, env=env).returncode
    rows, stages = {}, {}
    for line in log.read_text().splitlines():
        if line.startswith("CASE,"):
            _, n, i, j, v, ns = line.split(",")
            key = int(i), int(j)
            assert key not in rows and v in ("V", "X")
            rows[key] = (n, v, int(ns))
        elif line.startswith("STAGE,"):
            _, stage, ms = line.split(",")
            stages[stage] = float(ms)
    if status or len(rows) != 27:
        bad.append((name, engine, status, len(rows)))
    return rows, int(peak.read_text().split()[-1]), stages


pairs_file = (results / "pairs.csv").open("w", buffering=1)
pairs = csv.writer(pairs_file)
pairs.writerow(["model", "states", "property", "fairness", "kernel", "base", "lasso"])
times = csv.writer((results / "times.csv").open("w"))
times.writerow(["model", "states", "engine", "runs", "verified", "violated",
                "verified_ms_median", "verified_ms_min", "verified_ms_max",
                "violated_ms_median", "violated_ms_min", "violated_ms_max", "peak_KiB_median"])
stages = csv.writer((results / "stages.csv").open("w"))
stages.writerow(["model", "states", "engine", "runs", "stage", "ms_median", "ms_min", "ms_max"])


def compare(name, commands, runs):
    seen = {e: [] for e in ("kernel", "base", "lasso")}
    graphs = {e: tmp / f"{name}.{e}.graph" for e in ("kernel", "base")}
    for _ in range(runs):
        for engine in ("kernel", "base"):
            seen[engine].append(once(name, engine, commands[engine], graphs[engine]))
        # The graph must not depend on the checker.
        if graphs["kernel"].read_bytes() != graphs["base"].read_bytes():
            bad.append((name, "graphs differ"))
        seen["lasso"].append(once(name, "lasso", [lean, graphs["kernel"]], graphs["kernel"]))
    count = 0
    for key in [(i, j) for i in range(9) for j in range(3)]:
        answers = {e: {r.get(key, ("?", "?"))[:2] for r, _, _ in rows} for e, rows in seen.items()}
        merged = set().union(*answers.values())
        if len(merged) != 1 or ("?", "?") in merged:
            bad.append((name, key, answers))
        else:
            count += 1
        one = {e: "/".join(sorted(v for _, v in a)) for e, a in answers.items()}
        states = sorted(n for n, _ in merged)[0]
        row = [name, states, *key, one["kernel"], one["base"], one["lasso"]]
        pairs.writerow(row)
        print("PAIR", *row, flush=True)
    for engine, rows in seen.items():
        line = [name, states, engine, runs]
        sums = {v: [sum(ns for _, w, ns in r.values() if w == v) / 1e6 for r, _, _ in rows] for v in "VX"}
        line += [sum(w == v for _, w, _ in rows[0][0].values()) for v in "VX"]
        for v in "VX":
            line += [f"{f(sums[v]):.3f}" for f in (median, min, max)]
        line.append(median(k for _, k, _ in rows))
        times.writerow(line)
        print("TIME", *line, flush=True)
        for stage in rows[0][2]:
            ms = [t[stage] for _, _, t in rows]
            line = [name, states, engine, runs, stage]
            line += [f"{f(ms):.3f}" for f in (median, min, max)]
            stages.writerow(line)
            print("STAGE", *line, flush=True)
    for g in graphs.values():
        g.unlink(missing_ok=True)
    return count


agreed = 0


def example(name, main, tags, flags, mode="Tlc"):
    global agreed
    for root in roots.values():
        path = root / f"examples/{name}.rs"
        if name == "race":
            source = (here / "race.rs").read_text()
            with (root / "Cargo.toml").open("a") as f:
                f.write('\n[[example]]\nname = "race"\nrequired-features = ["temporal"]\n')
        else:
            source = path.read_text().replace("fn main() {", "fn original_main() {")
        path.write_text(source + "\n" + export + """
fn main() {
    let flag = std::env::args().nth(1).unwrap() == "1";
    let _ = flag;
    let m = """ + main + """;
    let clock = std::time::Instant::now();
    let g = Graph::explore(&m, Mode::""" + mode + """, Limits::default()).unwrap();
    println!("STAGE,explore,{:.3}", clock.elapsed().as_secs_f64() * 1e3);
    compare_graph(&g, """ + tags + """);
}
""")
        sp.run(["cargo", "build", "-q", "--release", "--features", "temporal", "--example", name],
               cwd=root, check=True)
    for flag in flags:
        commands = {e: [roots[e] / "target/release/examples" / name, flag] for e in roots}
        agreed += compare(name + flag, commands, RUNS)


# Without implicit stuttering no run can wait at B, so only the choice at A matters.
example("race", "Race", "|s| *s == At::Goal, |s| *s == At::A, |_, a| *a == Do::Win", ["0"], "Terminal")
example("heartbeat", "Pair { partitions: flag }",
        "|s| s.up, |s| s.missed == 0, |_, a| matches!(a, Tick::Heartbeat)", ["0", "1"])
example("leader", "Proposers { defer: flag }",
        "|s| s.decided, |s| s.settled, |_, a| matches!(a, Step::Accept(_))", ["0", "1"])

binaries = {}
for engine, root in roots.items():
    mal = tmp / f"malachite-{engine}"
    sp.run(["git", "init", "-q", mal], check=True)
    sp.run(["git", "fetch", "-q", "--depth=1", "https://github.com/circlefin/malachite.git",
            "0a7347f3a73202336459626563dfef1bdf9546d1"], cwd=mal, check=True)
    sp.run(["git", "checkout", "-q", "FETCH_HEAD"], cwd=mal, check=True)
    path = root / "integration/malachite/check.rs"
    source = path.read_text().replace("fn main() {", "fn original_main() {")
    path.write_text(source + "\n" + export + """
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let m = Arc::new(Tendermint::new(config(&args)));
    let clock = std::time::Instant::now();
    let g = explore(&m, &args).unwrap();
    println!("STAGE,explore,{:.3}", clock.elapsed().as_secs_f64() * 1e3);
    let model = m.clone();
    compare_graph(&g, props::some_decided, props::all_decided,
        move |s, a| !model.adversarial(s, a));
}
""")
    program = ("import run, sys, pathlib; "
               "print('BINARY', run.build(run.pinned(pathlib.Path(sys.argv[1]))))")
    out = sp.run([sys.executable, "-c", program, mal], cwd=root, check=True, text=True, stdout=sp.PIPE,
                 env=os.environ | {"PYTHONPATH": str(path.parent)}).stdout
    binary = Path([x for x in out.splitlines() if x.startswith("BINARY ")][-1][7:])
    binaries[engine] = binary if binary.is_absolute() else root / binary
common = "faulty=0001 sched=turn early=0 nil=0 anyround=0 limit=5000000"
for name, params, runs in [("small", "rounds=1 adversary=2 relay=0 rcert=0", RUNS),
                           ("large", "rounds=5 adversary=4 relay=0 rcert=0", LARGE_RUNS)] + (
                               [("relay", "rounds=5 adversary=4 relay=1 rcert=1", LARGE_RUNS)] if os.environ.get("RELAY") else []):
    args = [*common.split(), *params.split()]
    agreed += compare("malachite-" + name, {e: [binaries[e], *args] for e in binaries}, runs)
print("AGREED", agreed, flush=True)
split = [r for r in csv.DictReader((results / "pairs.csv").open()) if r["model"] == "race0" and r["property"] == "0"]
if [r["kernel"] for r in split] != ["X", "X", "V"]:
    bad.append(("race0 does not separate weak from strong fairness", split))
if bad:
    sys.exit(str(bad))
