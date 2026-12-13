"""Run the experiment matrix and write `sample/`.

    python integration/malachite/experiments.py ../malachite            # everything
    python integration/malachite/experiments.py ../malachite L- N-      # only names with these prefixes

Each configuration runs in its own process so that peak memory is per configuration. Every
exported counterexample is then re-executed by `check replay`, which uses no checker code.
"""
import csv
from pathlib import Path
import platform
import subprocess
import sys

import run as launcher

here = Path(__file__).resolve().parent
root = here.parents[1]
sample = here / "sample"

TURN = "sched=turn early=0 nil=0 anyround=0"
LIVE = f"faulty=0001 rounds=5 adversary=4 {TURN}"
# (name, mutant or None, arguments). Bit i of `faulty` is validator i. Validator r mod 4
# proposes in round r.
EARLY = "rounds=5 adversary=3 sched=turn early=1 nil=0 anyround=0"
DIRECTED = f"faulty=0001 rounds=0 adversary=7 {TURN} precommits=0"
MATRIX = [
    # Liveness: which consensus-layer relay does termination depend on?
    ("L-relay-both", None, f"{LIVE} relay=1 rcert=1"),
    ("L-relay-polka-only", None, f"{LIVE} relay=1 rcert=0"),
    ("L-relay-round-only", None, f"{LIVE} relay=0 rcert=1"),
    ("L-relay-none", None, f"{LIVE} relay=0 rcert=0"),
    # Liveness: how many adversary messages? Five exceeded the five-million-state limit.
    ("L-budget-0", None, f"faulty=0001 rounds=5 adversary=0 {TURN}"),
    ("L-budget-1", None, f"faulty=0001 rounds=5 adversary=1 {TURN}"),
    ("L-budget-2", None, f"faulty=0001 rounds=5 adversary=2 {TURN}"),
    ("L-budget-3", None, f"faulty=0001 rounds=5 adversary=3 {TURN}"),
    # Liveness: one timer may fire early. Which validator is Byzantine?
    ("L-early-v0", None, f"faulty=0001 {EARLY}"),
    ("L-early-v1", None, f"faulty=0010 {EARLY}"),
    ("L-early-v2", None, f"faulty=0100 {EARLY}"),
    ("L-early-v3", None, f"faulty=1000 {EARLY}"),
    # Liveness: weaker synchrony and a richer adversary.
    ("L-any-timer-order", None, f"faulty=0001 rounds=5 adversary=3 {TURN} order=0"),
    ("L-nil-any-round", None, "faulty=0001 rounds=5 adversary=2 sched=turn early=0"),
    ("L-adversary-certificates", None, f"faulty=0001 rounds=5 adversary=3 {TURN} certs=1"),
    # Safety under more asynchrony.
    ("S-unordered", None, "faulty=1000 rounds=0 sched=unordered adversary=1 order=0"),
    ("S-batch", None, "faulty=1000 rounds=1 sched=batch early=1 adversary=2"),
    ("S-turn-early", None, "faulty=0001 rounds=1 sched=turn early=1 adversary=3"),
    ("S-invalid-value", None, f"faulty=0001 rounds=1 adversary=4 {TURN} invalid=1"),
    # Negative controls: the checker must find these.
    ("N-two-faulty-10", None, f"faulty=1001 rounds=0 adversary=10 {TURN} limit=7000000"),
    ("N-two-faulty-8", None, f"faulty=1001 rounds=0 adversary=8 {TURN}"),
    ("N-quorum-third", None, f"faulty=0001 rounds=0 adversary=6 {TURN} quorum=1/3"),
    # The directed scope used for the mutants, on unmodified Malachite.
    ("N-directed-original", None, DIRECTED),
]
for mutant in launcher.MUTANTS:
    MATRIX.append((f"M-{mutant}-live", mutant, f"{LIVE} relay=1 rcert=1"))
    MATRIX.append((f"M-{mutant}-directed", mutant, DIRECTED))

HEADER = [
    "name", "arguments", "states", "transitions", "depth", "graph_s", "property", "verdict",
    "check_s", "trace_steps", "oracle", "peak_rss_mib", "wall_s", "replay",
]


def main():
    checkout = launcher.pinned(Path(sys.argv[1]))
    wanted = sys.argv[2:]
    todo = [m for m in MATRIX if not wanted or any(m[0].startswith(w) for w in wanted)]
    sample.mkdir(exist_ok=True)
    traces = sample / "traces"
    out = sample / "results.csv"
    rows = []
    if out.exists() and wanted:
        with out.open(newline="") as f:
            rows = [r for r in csv.reader(f)][1:]
        rows = [r for r in rows if r[0] not in {m[0] for m in todo}]
    binaries = {}
    for name, mutant, arguments in todo:
        if mutant not in binaries:
            binaries[mutant] = launcher.build(checkout, mutant)
        binary = str(binaries[mutant])
        command = [sys.executable, str(here / "peak.py"), binary, "run", f"name={name}",
                   f"out={traces}", *arguments.split(), "limit=5000000"]
        print(name, flush=True)
        text = subprocess.run(command, capture_output=True, text=True).stdout
        peak = wall = ""
        mine = []
        for line in text.splitlines():
            if line.startswith("CSV,"):
                mine.append(line.split(",")[1:])
            elif line.startswith("peak_rss_mib="):
                peak, wall = (part.split("=")[1] for part in line.split()[:2])
        if not mine:
            mine = [[name, arguments, "", "", "", "", "run", "FAILED", "", "", ""]]
            print(text[-2000:], flush=True)
        for r in mine:
            replay = ""
            stem = traces / f"{name}.{r[6].translate(str.maketrans(' />,', '____'))}.json"
            if r[7] == "Violated" and stem.exists():
                done = subprocess.run([binary, "replay", str(stem)], capture_output=True, text=True)
                replay = "confirmed" if done.returncode == 0 and "confirmed:" in done.stdout else "FAILED"
                stem.with_suffix(".replay.txt").write_text(done.stdout + done.stderr)
            rows.append(r + [peak, wall, replay])
            print("   ", r[6], r[7], r[10], replay, flush=True)
        with out.open("w", newline="") as f:
            csv.writer(f).writerows([HEADER] + rows)
    rustc = subprocess.check_output(["rustc", "--version"], text=True).strip()
    tl = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    (sample / "environment.txt").write_text(
        f"stateright-tl {tl} plus the uncommitted integration/malachite directory\n"
        f"malachite {launcher.REV}\n{rustc}\n{platform.platform()}\n{platform.processor()}\n"
    )


if __name__ == "__main__":
    main()
