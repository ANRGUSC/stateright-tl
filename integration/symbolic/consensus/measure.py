"""Time release-mode graph checks. Run from integration/symbolic on Linux."""
import csv
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import time


def limit():
    cap = 2 * 1024**3
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))


def run(path, out, trials, timeout):
    data = json.loads(path.read_text())
    expected = data["native"]
    k = data["depth"]
    edges = data["edges"]
    # Also test the prefix just before the first bad state. This graph still
    # contains bad labels and forces a genuine negative reachability query.
    bounds = [k]
    if len(expected) > 1 and len(edges) < 1000:
        bounds.append(len(expected) - 2)
    for bound in bounds:
        unsafe = bool(expected) and len(expected) <= bound + 1
        want = "violation" if unsafe else "safe_through"
        for trial in range(trials):
            for engine in rng.sample(["auto", "bfs", "manyan", "z3"], 4):
                cmd = ["target/release/consensus", engine, path, str(timeout), str(bound)]
                start = time.perf_counter()
                p = subprocess.run(cmd, capture_output=True, text=True, preexec_fn=limit,
                                   timeout=timeout/1000 + 10)
                elapsed = (time.perf_counter()-start)*1000
                if p.returncode not in (0,1,2) or not p.stdout:
                    raise RuntimeError((cmd,p.stderr[-500:]))
                result = json.loads(p.stdout)
                v = result["verdict"]
                error = result["error"] or ""
                if v == "unknown" and engine in ("auto", "bfs"):
                    raise RuntimeError((cmd,error))
                if v not in (want,"unknown"):
                    raise ValueError((cmd,want,result))
                ids = result["path"]
                if v == "violation":
                    assert len(ids)<=bound+1 and ids[0] in data["initial"] and data["bad"][ids[-1]]
                    assert all(t in edges[s] for s,t in zip(ids,ids[1:]))
                out.writerow([path.stem, bound, len(edges), sum(map(len,edges)),
                              round(data["explore_ms"],4), want, trial, engine,
                              result["backend"],v,round(result["parse_ms"],5),
                              round(result["check_ms"],5),round(elapsed,4),
                              json.dumps(ids),error[:100].replace("\n"," ")])
                sys.stdout.flush()


if __name__ == "__main__":
    if not all(os.environ.get(k) for k in ("Z3","MANYAN")):
        sys.exit("Set MANYAN and Z3")
    rng=random.Random(17)
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow("case depth states edges native_ms expected trial request selected verdict parse_ms check_ms wall_ms path diagnostic".split())
    paths = sorted(Path(sys.argv[1]).glob("*.json"),key=lambda p:(p.stat().st_size,p.name))
    if not paths:
        sys.exit("no graphs")
    for path in paths:
        print(path.stem,file=sys.stderr,flush=True)
        run(path,out,3,5000)
