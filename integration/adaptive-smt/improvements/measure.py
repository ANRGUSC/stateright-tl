"""Shared benchmark runner for the improvement experiments. Linux, Python 3.10+.

    from measure import Case, measure, medians
    rows = measure([Case("raft-2048", "bfs", [binary, ...], r"^PASS")], "out.csv", reps=5)

Every run is a fresh process. A machine-wide lock serializes measurements, and
the order of the cases rotates between repetitions. foreign_cpu_s is CPU used by
other processes during a run, so contaminated rows are visible instead of silent.
With BENCH_QUIET=1 a run that lost more than 10% of a core to others is repeated,
whatever its own time was, and measure() fails if the machine never gets quiet.
A run that times out or whose output misses `expect` is recorded with ok=0 and
never enters a median.
"""
import csv
from dataclasses import dataclass, field
import fcntl
import os
import re
import resource
import shutil
import signal
import statistics
import subprocess
import tempfile
import time

LOCK = "/tmp/adaptive-smt-bench.lock"
FIELDS = ["case", "method", "rep", "ok", "wall_ms", "cpu_ms", "max_rss_mb",
          "foreign_cpu_s", "instructions", "output"]


@dataclass
class Case:
    case: str
    method: str
    cmd: list
    expect: str = r"\S"
    timeout: float = 60
    env: dict = field(default_factory=dict)


def _busy():
    # user nice system idle iowait irq softirq steal
    v = list(map(int, open("/proc/stat").readline().split()[1:9]))
    return (sum(v) - v[3] - v[4]) / os.sysconf("SC_CLK_TCK")


def once(case):
    with tempfile.TemporaryFile("w+") as out:
        busy, start = _busy(), time.perf_counter()
        p = subprocess.Popen(list(map(str, case.cmd)), stdout=out, stderr=subprocess.STDOUT,
                             env={**os.environ, **case.env}, start_new_session=True)
        timed_out = False

        def expire(*_):
            nonlocal timed_out
            timed_out = True
            os.killpg(p.pid, signal.SIGKILL)
        old = signal.signal(signal.SIGALRM, expire)
        signal.setitimer(signal.ITIMER_REAL, case.timeout)
        try:
            _, status, use = os.wait4(p.pid, 0)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old)
        wall = time.perf_counter() - start
        p.returncode = os.waitstatus_to_exitcode(status)
        cpu = use.ru_utime + use.ru_stime
        foreign = max(0.0, _busy() - busy - cpu)
        out.seek(0)
        text = out.read().strip()
    own = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    ok = not timed_out and re.search(case.expect, text, re.M) is not None
    return dict(case=case.case, method=case.method, ok=int(ok), wall_ms=round(wall * 1e3, 3),
                cpu_ms=round(cpu * 1e3, 3),
                # The child inherits this process's peak at fork, so a value no larger
                # than ours says nothing about the child. Leave it blank.
                max_rss_mb=round(use.ru_maxrss / 1024, 1) if use.ru_maxrss > 1.05 * own else "",
                foreign_cpu_s=round(foreign, 2), instructions="",
                output="TIMEOUT" if timed_out else text.replace("\n", " ")[-160:])


def noisy(row):
    # /proc/stat ticks are 10 ms, so allow a few ticks of rounding on short runs.
    return row["foreign_cpu_s"] > max(0.04, 0.1 * row["wall_ms"] / 1e3)


def quiet_once(case, attempts=20):
    if os.environ.get("BENCH_QUIET") != "1":
        return once(case)
    for _ in range(attempts):
        row = once(case)
        if not noisy(row):
            return row
        time.sleep(1)
    raise RuntimeError(f"machine not quiet while measuring {case.case} {case.method}")


def instructions(case, timeout=600):
    """Callgrind guest instructions for the whole process tree's root, or ''."""
    if not shutil.which("valgrind"):
        return ""
    with tempfile.TemporaryDirectory() as d:
        r = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={d}/out",
                            *map(str, case.cmd)], capture_output=True, text=True,
                           timeout=timeout, env={**os.environ, **case.env})
    m = re.search(r"Collected : (\d+)", r.stderr)
    return int(m[1]) if m and re.search(case.expect, r.stdout + r.stderr, re.M) else ""


def measure(cases, path, reps=5, count_instructions=False):
    rows = []
    with open(LOCK, "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for rep in range(reps):
            k = rep % len(cases)
            for case in cases[k:] + cases[:k]:
                rows.append(dict(quiet_once(case), rep=rep))
        if count_instructions:
            for case in cases:
                rows.append({**dict.fromkeys(FIELDS, ""), "case": case.case, "method": case.method,
                             "rep": "callgrind", "ok": 1, "instructions": instructions(case)})
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        w.writeheader()
        w.writerows(rows)
    return rows


def medians(rows, key="wall_ms"):
    """{(case, method): (median, successes, attempts)} over timed runs."""
    groups = {}
    for r in rows:
        if r["rep"] != "callgrind":
            groups.setdefault((r["case"], r["method"]), []).append(r)
    return {k: (statistics.median(x[key] for x in g if x["ok"]) if any(x["ok"] for x in g) else None,
                sum(x["ok"] for x in g), len(g)) for k, g in groups.items()}


if __name__ == "__main__":
    # Self-test: success, wrong output, timeout and rotation.
    with tempfile.NamedTemporaryFile(suffix=".csv") as tmp:
        got = medians(measure([Case("t", "ok", ["echo", "PASS 1"], "^PASS"),
                               Case("t", "wrong", ["echo", "FAIL"], "^PASS"),
                               Case("t", "slow", ["sleep", "5"], timeout=.2)], tmp.name, reps=3))
    assert got["t", "ok"][1:] == (3, 3)
    assert got["t", "wrong"] == (None, 0, 3) == got["t", "slow"]
    assert noisy(dict(foreign_cpu_s=.5, wall_ms=1000)) and not noisy(dict(foreign_cpu_s=.04, wall_ms=5))
    print("measure.py self-test passed")
