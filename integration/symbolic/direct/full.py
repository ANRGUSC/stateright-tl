"""On-demand native extraction. Run before any snapshot experiments."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "consensus/malachite"))
import exports

if "FULL_MAL_TARGET" in os.environ:
    exports.TARGET = Path(os.environ["FULL_MAL_TARGET"]).resolve()
target = Path(os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
worker = target / "debug/frontier"
raft = Path(os.getenv("RAFT_EXPORT", "consensus/raft/target/release/srtl-raft-export"))


def check(command, depth, first, cap=False):
    for backend in ("manyan", "z3"):
        start = time.monotonic()
        p = subprocess.run(command, env=dict(os.environ, SRTL_LAZY=backend,
                                            SRTL_FRONTIER=str(worker)),
                           capture_output=True, text=True, timeout=90)
        if cap and p.returncode and "unknown: state cap" in p.stderr:
            continue
        if p.returncode or cap:
            raise RuntimeError((command, p.stdout, p.stderr))
        data = json.loads(p.stdout)
        n = len(data["path"])
        if (data["backend"] != backend or data["calls"] < 1 or data["depth"] != depth
                or (not first and n) or (first and not first < n <= depth + 1)):
            raise ValueError(data)
        print(command[0].name, round(time.monotonic()-start, 3), data, flush=True)
        if n:
            print(p.stderr, flush=True)


if __name__ == "__main__":
    check([raft, "3", "2", "normal", "1", "-"], 2, None, cap=True)
    for fault in (False, True):
        for d in (1, 2, 3):
            check([raft, "3", str(d), "fault" if fault else "normal", "200000", "-"],
                  d, 2 if fault and d >= 2 else None)
    for fault in (False, True):
        mal = exports.build(fault)
        for d, budget in [(2, 0), (8, 0), (8, 1)]:
            check([mal, "-", str(d), "sched=turn", "faulty=1000", f"adversary={budget}",
                   "early=0", "rounds=1", "nil=0", "anyround=0"],
                  d, 3 if fault and d >= 3 else None)
