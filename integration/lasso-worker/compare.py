"""Check the same queries with both engines on real models, and measure them.

    python3 integration/lasso-worker/compare.py                                    # heartbeat and leader election
    python3 integration/lasso-worker/compare.py --malachite ../malachite           # also Malachite's consensus driver
    python3 integration/lasso-worker/compare.py --malachite ../malachite --bench   # also each engine alone, repeated

Run it from anywhere after setup.sh. Malachite has to be a checkout of the revision in integration/malachite/run.py.
Every query has to end in agreement, every violation of either engine has to replay on the model, and the
162 queries of the first experiment have to give the verdicts recorded in results/baseline.csv. Anything else, a
missing answer included, fails the run. Writes results.csv, summary.json and summary.md to --out.
"""
import argparse, csv, json, os, platform, statistics, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
PHASES = ["startup", "evaluate", "encode", "transport", "load", "parse", "check", "validate", "total"]
TURN = "faulty=0001 sched=turn early=0 nil=0 anyround=0 limit=5000000"
MALACHITE = [
    # The two of the first experiment, then L-relay-polka-only, where termination holds.
    ("malachite-small", f"{TURN} rounds=1 adversary=2 relay=0 rcert=0"),
    ("malachite-large", f"{TURN} rounds=5 adversary=4 relay=0 rcert=0"),
    ("malachite-relay", f"{TURN} rounds=5 adversary=4 relay=1 rcert=0 termination=1"),
]


def commands(args):
    build = ["cargo", "build", "--quiet", "--release", "--features", "temporal-lasso"]
    subprocess.run(build + ["--example", "heartbeat", "--example", "leader"], cwd=root, check=True)
    for name in ["heartbeat", "leader"]:
        yield name, [str(root / "target/release/examples" / name), "compare"]
    if args.malachite:
        sys.path.insert(0, str(root / "integration/malachite"))
        import run as launcher

        binary = str(launcher.build(launcher.pinned(args.malachite), lasso=True))
        for name, options in MALACHITE:
            if not args.only or name in args.only:
                yield name, [binary, "compare", f"name={name}", *options.split()]


def kind(engine):
    """V, X or N for a conclusion, and ? for none."""
    if engine is None:
        return ""
    v = engine["verdict"]
    if v == "Verified":
        return "V"
    if isinstance(v, dict) and "Violated" in v:
        return "X"
    return "N" if v == {"Inconclusive": "NoFairBehavior"} else "?"


def run(command, backend, trials):
    env = dict(os.environ, LASSO_BACKEND=backend, LASSO_TRIALS=str(trials))
    r = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE)
    lines = [json.loads(line) for line in r.stdout.splitlines()]
    return r.returncode, lines


def examine(lines, backend, trials, problems):
    """One row per query. Everything that is not a replayed, agreed conclusion is a problem."""
    rows, models = [], {}
    for x in lines:
        model = models.setdefault(x["model"], {})
        if "report" not in x:
            model.update(x)
            continue
        report = x["report"]
        row = dict(backend=backend, model=x["model"], states=model["stats"]["states"], steps=model["stats"]["edges"],
                   trial=x["trial"], fairness=x["fairness"], property=x["property"])
        for name in ["rust", "lasso"]:
            engine = report[name]
            row[name] = kind(engine)
            if engine is None:
                continue
            where = f"{backend} {x['model']} {x['fairness']}/{x['property']} {name}"
            if row[name] not in "VX":
                problems.append(f"{where}: {engine['verdict']} {engine['failure']}")
            if row[name] == "X" and not engine["replayed"]:
                problems.append(f"{where}: a violation was not replayed")
            for phase in PHASES:
                if name == "lasso" or phase in ("check", "validate", "total"):
                    row[f"{name}_{phase}_ms"] = round(engine["times"][phase + "_ms"], 4)
            if name == "lasso":
                row["worker_peak_kib"] = engine["worker_peak_kib"]
                model["worker"] = engine["worker"]
                model["worker_peak_kib"] = max(model.get("worker_peak_kib", 0), engine["worker_peak_kib"] or 0)
        if backend == "both" and report["consensus"] != "Agree":
            problems.append(f"{x['model']} {x['fairness']}/{x['property']}: {report['consensus']}")
        rows.append(row)
    for name, model in models.items():
        if "peak" not in model:
            problems.append(f"{backend} {name}: the run did not finish")
        mine = [r for r in rows if r["model"] == name]
        if trials and len({(r["trial"], r["fairness"], r["property"]) for r in mine}) != len(mine):
            problems.append(f"{backend} {name}: a query was answered twice")
    return rows, models


def against_baseline(rows, malachite, problems):
    """The first experiment paired one Rust and one Lasso verdict for each of 162 queries."""
    with (here / "results/baseline.csv").open() as f:
        old = {(r["model"], r["fairness"], r["property"]): r for r in csv.DictReader(f)}
    new = {(r["model"], r["fairness"], r["property"]): r for r in rows if r["backend"] == "both" and r["trial"] == 0}
    counts = Counter()
    for key, r in old.items():
        if not malachite(key[0]):
            continue
        if key not in new:
            counts["absent"] += 1
            problems.append(f"{key}: absent")
        elif (new[key]["rust"], new[key]["lasso"], str(new[key]["states"])) != (r["rust"], r["lasso"], r["states"]):
            counts["changed"] += 1
            problems.append(f"{key}: was {r['rust']}{r['lasso']} on {r['states']} states, now {new[key]}")
        else:
            counts["same"] += 1
            counts["verified" if r["rust"] == "V" else "violated"] += 1
    return dict(counts)


def spread(values):
    """Median, with the interquartile range or, for fewer than four values, the full range."""
    values = sorted(values)
    if len(values) < 4:
        return [round(statistics.median(values), 3), round(values[-1] - values[0], 3)]
    q = statistics.quantiles(values, n=4)
    return [round(q[1], 3), round(q[2] - q[0], 3)]


def summarize(rows):
    """Per backend, model and verdict: the total over the queries, as median and IQR over the trials."""
    totals = defaultdict(lambda: defaultdict(float))
    queries = defaultdict(set)
    for r in rows:
        for engine in ["rust", "lasso"]:
            if r[engine]:
                key = (r["backend"], r["model"], engine, r[engine])
                queries[key].add((r["fairness"], r["property"]))
                for column, value in r.items():
                    if column.startswith(engine + "_"):
                        totals[key, column[len(engine) + 1 :]][r["trial"]] += value
    out = []
    for key in sorted(queries):
        entry = dict(zip(["backend", "model", "engine", "verdict"], key), queries=len(queries[key]))
        for (k, phase), by_trial in totals.items():
            if k == key:
                entry[phase] = spread(by_trial.values())
        out.append(entry)
    return out


def table(header, rows):
    line = lambda cells: "| " + " | ".join(str(c) for c in cells) + " |"
    return "\n".join([line(header), line(["---"] * len(header)), *map(line, rows), ""])


def markdown(summary):
    text = ["# Rust and Lasso on the same graphs\n", "Generated by compare.py. Times in milliseconds.\n"]
    env = summary["environment"]
    text.append("\n".join(f"* {k}: {v}" for k, v in env.items()) + "\n")
    c, b = summary["counts"], summary["baseline"]
    text.append(f"{c['queries']} paired queries: {c['V']} verified, {c['X']} violated, {c['N']} without a fair run, "
                f"{c['?']} inconclusive. {c['problems']} problems. Both engines' violations replayed on the model: {c['replayed']}.\n")
    text.append(f"Against the first experiment: {b.get('same', 0)} the same ({b.get('verified', 0)} verified, "
                f"{b.get('violated', 0)} violated), {b.get('changed', 0)} changed, {b.get('absent', 0)} absent.\n")
    text.append("## Graphs\n")
    text.append(table(["model", "states", "steps with stutters", "explore", "Rust process peak KiB, by backend", "worker peak KiB"],
                      [[n, m["states"], m["steps"], round(m["explore_ms"], 1), m["peaks"], m["worker_peak_kib"]]
                       for n, m in summary["models"].items()]))
    text.append("## Time for all queries with a verdict, median over trials (interquartile range, or full range for fewer than four trials)\n")
    show = lambda e, p: "" if p not in e else f"{e[p][0]}" + f" ({e[p][1]})"
    rows = [[e["backend"], e["model"], e["engine"], e["verdict"], e["queries"], *(show(e, p + "_ms") for p in PHASES)]
            for e in summary["times"]]
    text.append(table(["backend", "model", "engine", "verdict", "queries", *PHASES], rows))
    return "\n".join(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--malachite", type=Path)
    parser.add_argument("--only", action="append", help="only these Malachite configurations")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--trials", type=int, default=5, help="for --bench")
    parser.add_argument("--large-trials", type=int, default=3, help="for --bench on graphs of over 100000 states")
    parser.add_argument("--out", type=Path, default=root / "target/lasso")
    args = parser.parse_args()
    rows, models, problems = [], {}, []
    for name, command in commands(args):
        for backend in ["both", "rust", "lasso"] if args.bench else ["both"]:
            trials = 1
            if args.bench:
                trials = args.large_trials if name in ("malachite-large", "malachite-relay") else args.trials
            status, lines = run(command, backend, trials)
            if status or not lines:
                problems.append(f"{backend} {name}: exit status {status}")
            new, found = examine(lines, backend, trials, problems)
            print(f"{backend:<6}{name:<16}{len(new)} queries", flush=True)
            rows += new
            for n, m in found.items():
                old = models.setdefault(n, dict(states=m["stats"]["states"], steps=m["stats"]["edges"],
                                                explore_ms=m["explore_ms"], peaks={}, worker_peak_kib=0))
                old["peaks"][backend] = m.get("peak")
                old["worker_peak_kib"] = max(old["worker_peak_kib"], m.get("worker_peak_kib", 0))
                old["worker"] = m.get("worker") or old.get("worker")
    wanted = lambda m: m.startswith(("heartbeat", "leader")) or bool(args.malachite) and (not args.only or m in args.only)
    baseline = against_baseline(rows, wanted, problems)
    paired = [r for r in rows if r["backend"] == "both" and r["trial"] == 0]
    counts = Counter({"V": 0, "X": 0, "N": 0, "?": 0})
    counts.update(r["rust"] if r["rust"] == r["lasso"] else "?" for r in paired)
    replayed = sum((r["rust"] == "X") + (r["lasso"] == "X") for r in paired)
    git = lambda *a: subprocess.check_output(["git", *a], cwd=root, text=True).strip()
    cpu = next((l.split(":")[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), platform.processor())
    workers = [m["worker"] for m in models.values() if m.get("worker")]
    summary = dict(
        environment=dict(commit=git("rev-parse", "HEAD") + (" with local changes" if git("status", "--porcelain") else ""),
                         rustc=subprocess.check_output(["rustc", "--version"], text=True).strip(), cpu=f"{cpu}, {os.cpu_count()} threads",
                         system=platform.platform(), lasso=workers and workers[0]["lasso"], lean=workers and workers[0]["lean"],
                         trials=f"{args.trials}, large graphs {args.large_trials}" if args.bench else 1),
        counts=dict(counts, queries=len(paired), replayed=replayed, problems=len(problems)),
        baseline=baseline, problems=problems, models=models, times=summarize(rows))
    args.out.mkdir(parents=True, exist_ok=True)
    columns = list(dict.fromkeys(c for r in rows for c in r))
    with (args.out / "results.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, columns, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    (args.out / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    (args.out / "summary.md").write_text(markdown(summary))
    print(json.dumps(dict(counts=summary["counts"], baseline=baseline)))
    if problems:
        sys.exit("\n".join(problems[:50]))


if __name__ == "__main__":
    main()
