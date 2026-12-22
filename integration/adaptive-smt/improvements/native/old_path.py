"""Time the phases of the original Python SMT path without changing it."""
import time
START = time.perf_counter()
import json
from pathlib import Path
import subprocess
import sys

import z3
IMPORT = time.perf_counter() - START
BASE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(BASE / "engine"), str(BASE / "extraction")]
spent = dict(emit=0.0, unroll=0.0, solve=0.0)


def timed(owner, name, bucket):
    inner = getattr(owner, name)

    def wrapper(*args, **kwargs):
        start = time.perf_counter()
        try:
            return inner(*args, **kwargs)
        finally:
            spent[bucket] += time.perf_counter() - start
    setattr(owner, name, wrapper)


scope = json.loads(sys.argv[1])
extracted = scope[0] in ("raft", "reno")
if extracted:
    from run import Extracted as Engine
else:
    from hybrid import Region as Engine
timed(subprocess, "check_output", "emit")  # start the Rust emitter and read it
start = time.perf_counter()
region = Engine(scope)
parse = time.perf_counter() - start - spent["emit"]
timed(region.s, "check", "solve")
timed(region, "extend", "unroll")
if not extracted:
    timed(region, "bad", "unroll")
answer = region.check(8000) if extracted else region.check(scope, 8000)
total = time.perf_counter() - START
print(answer, " ".join(f"{k}={v*1000:.3f}" for k, v in dict(
    imports=IMPORT, emit=spent["emit"], parse=parse, unroll=spent["unroll"],
    solve=spent["solve"], total=total).items()))
