"""Run the unmutated matrix under Stateright itself and compare with `sample/results.csv`.

    python integration/malachite/baselines.py ../malachite ../stateright-upstream ../stateright-all-prs
    python integration/malachite/baselines.py ../malachite ../stateright-upstream ../stateright-all-prs L- S-batch
    python integration/malachite/baselines.py --compare

The second checkout is Stateright 0.31.0. The third is the tree that `prs.py` builds. Each
configuration runs four times: both builds, breadth first and depth first. Rows for other
configurations already in `sample/baseline.csv` are kept. `--compare` only rewrites
`sample/comparison.txt` from the two CSV files.
"""
import csv
from pathlib import Path
import subprocess
import sys

import experiments
import run as launcher

here = Path(__file__).resolve().parent
sample = here / "sample"
HEADER = [
    "name", "arguments", "build", "search", "states", "generated", "depth", "seconds",
    "property", "how", "verdict", "trace_steps", "note", "peak_rss_mib", "wall_s",
]
BUILDS = {"base": "Stateright 0.31.0", "prs": "0.31.0 + open PRs"}


def load(path):
    if not path.exists():
        return []
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def compare():
    """Write `comparison.txt`: verdicts against Stateright-TL, then cost."""
    tl = load(sample / "results.csv")
    base = load(sample / "baseline.csv")
    verdict = {(r["name"], r["property"]): r["verdict"] for r in tl}
    lines = ["Verdicts where both tools answered. Rows are build, search and how the property",
             "was stated (see baseline.rs).", "",
             f"{'build':<6}{'search':<8}{'how':<10}{'same':>6}{'differ':>8}"]
    tally, differ, unstated = {}, [], {}
    for r in base:
        key = (r["build"], r["search"], r["how"])
        theirs = verdict.get((r["name"], r["property"]))
        if r["verdict"] == "not expressible":
            unstated.setdefault((r["build"], r["property"].split(" by round")[0], r["note"]),
                                set()).add(r["name"])
        elif theirs is not None:
            same = r["verdict"] == theirs
            tally.setdefault(key, [0, 0])[0 if same else 1] += 1
            if not same:
                differ.append(f"  {r['name']}, {r['property']}: {r['build']} {r['search']} "
                              f"{r['how']} {r['verdict']}, Stateright-TL {theirs}")
    for (build, search, how), (same, other) in sorted(tally.items()):
        lines.append(f"{build:<6}{search:<8}{how:<10}{same:>6}{other:>8}")
    lines += ["", "Differences:"] + (differ or ["  none"])
    lines += ["", "Not expressible, by build, property family and reason, with configurations:"]
    for (build, family, why), names in sorted(unstated.items()):
        lines.append(f"  {build}: {family} ({why}): {len(names)}")
    replays = [r for r in base if r["note"] in ("replayed", "REPLAY FAILED")]
    failed = sum(r["note"] == "REPLAY FAILED" for r in replays)
    lines += ["", f"Reported paths re-executed on the model: {len(replays)}, failed: {failed}"]

    lines += ["", "Cost. Seconds are exploration plus all checks. Memory is peak RSS in MiB.", "",
              f"{'name':<26}{'states':>9}  {'Stateright-TL':>15}"
              + "".join(f"  {b + ' ' + s:>15}" for b in BUILDS for s in ("bfs", "dfs"))]
    first = {}
    for r in tl:
        first.setdefault(r["name"], r)
    runs = {}
    for r in base:
        runs.setdefault((r["name"], r["build"], r["search"]), r)
    for name, r in first.items():
        if not any(k[0] == name for k in runs):
            continue
        cells = [f"{float(r['wall_s']):.1f}s {float(r['peak_rss_mib']):.0f}"]
        mismatch = ""
        for b in BUILDS:
            for s in ("bfs", "dfs"):
                x = runs.get((name, b, s))
                cells.append(f"{float(x['wall_s']):.1f}s {float(x['peak_rss_mib']):.0f}"
                             if x else "-")
                if x and x["states"] != r["states"]:
                    mismatch = "  STATE COUNT DIFFERS"
        lines.append(f"{name:<26}{int(r['states']):>9}  " + "  ".join(f"{c:>15}" for c in cells)
                     + mismatch)
    (sample / "comparison.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


def main():
    if sys.argv[1:] == ["--compare"]:
        return compare()
    malachite = launcher.pinned(Path(sys.argv[1]))
    checkouts = {"base": Path(sys.argv[2]), "prs": Path(sys.argv[3])}
    wanted = sys.argv[4:]
    todo = [m for m in experiments.MATRIX
            if m[1] is None and (not wanted or any(m[0].startswith(w) for w in wanted))]
    out = sample / "baseline.csv"
    names = {m[0] for m in todo}
    rows = [[r[h] for h in HEADER] for r in load(out) if r["name"] not in names]
    binaries = {
        mode: launcher.build(malachite, None, (mode, launcher.stateright(path, mode)))
        for mode, path in checkouts.items()
    }
    for name, _, arguments in todo:
        for mode, binary in binaries.items():
            for search in ("bfs", "dfs"):
                command = [sys.executable, str(here / "peak.py"), str(binary), "run",
                           f"name={name}", f"search={search}", *arguments.split(),
                           "limit=5000000"]
                print(name, mode, search, flush=True)
                text = subprocess.run(command, capture_output=True, text=True).stdout
                peak = wall = ""
                mine = []
                for line in text.splitlines():
                    if line.startswith("CSV,"):
                        mine.append(line.split(",")[1:])
                    elif line.startswith("peak_rss_mib="):
                        peak, wall = (part.split("=")[1] for part in line.split()[:2])
                if not mine:
                    mine = [[name, arguments, mode, search, "", "", "", "", "run", "", "FAILED",
                             "", ""]]
                    print(text[-2000:], flush=True)
                rows += [r + [peak, wall] for r in mine]
                print("   ", mine[0][4], "states,", wall, "s,", peak, "MiB", flush=True)
                with out.open("w", newline="") as f:
                    csv.writer(f).writerows([HEADER] + rows)
    compare()


if __name__ == "__main__":
    main()
