"""Shared benchmark runner for the improvement experiments. Linux, Python 3.10+.

    from measure import Case, measure, medians
    rows = measure([Case("raft-2048", "bfs", [binary, ...], r"^PASS")], "out.csv", reps=5)

Every run is a fresh process. A machine-wide lock serializes measurements, and
the order of the cases rotates between repetitions. foreign_cpu_s is CPU used by
other processes during a run, so contaminated rows are visible instead of silent.
With BENCH_QUIET=1 a run is repeated, whatever its own time was, if others used more
than 10% of a core over at least 100 ms from its start (40% for the shortest runs,
since the kernel counts 10 ms ticks). measure() fails if the machine never gets quiet.
A run that times out or whose output misses `expect` is recorded with ok=0 and
never enters a median. A table must therefore show or exclude cells with failures.
"""
import csv
import contextlib
import ctypes
from dataclasses import dataclass, field
import fcntl
import os
import re
import resource
import shutil
import signal
import statistics
import subprocess
import sys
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
    """CPU seconds used by processes, or taken by the hypervisor, since boot. Interrupt
    time is left out: a run that forks and pauses many processes causes it itself."""
    # user nice system idle iowait irq softirq steal
    v = list(map(int, open("/proc/stat").readline().split()[1:9]))
    return (v[0] + v[1] + v[2] + v[7]) / os.sysconf("SC_CLK_TCK")


def _reap(pgid):
    """Kill what is left of a run's process group. Returns the CPU seconds it used,
    which wait4 on the root misses if the root died before its children."""
    try:
        os.killpg(pgid, signal.SIGKILL)
    except ProcessLookupError:
        return 0.0
    cpu = 0.0
    while True:
        try:
            use = os.wait4(-pgid, 0)[2]
        except ChildProcessError:
            return cpu
        cpu += use.ru_utime + use.ru_stime


def once(case):
    ctypes.CDLL(None).prctl(36, 1, 0, 0, 0)  # PR_SET_CHILD_SUBREAPER: orphans become ours
    with tempfile.TemporaryFile("w+") as out:
        busy, start = _busy(), time.perf_counter()
        p = subprocess.Popen(list(map(str, case.cmd)), stdout=out, stderr=subprocess.STDOUT,
                             env={**os.environ, **case.env}, start_new_session=True)
        timed_out = False

        def expire(*_):
            nonlocal timed_out
            timed_out = True
            with contextlib.suppress(ProcessLookupError):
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
        cpu = use.ru_utime + use.ru_stime + _reap(p.pid)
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


def contention(rows):
    """One sentence for a report. Accepts rows read back from the CSV."""
    runs = [dict(foreign_cpu_s=float(r["foreign_cpu_s"]), wall_ms=float(r["wall_ms"]))
            for r in rows if str(r["foreign_cpu_s"]) != ""]
    return (f"Other processes used more than 10% of a core (at least 40 ms) in {sum(map(noisy, runs))} of "
            f"{len(runs)} timed runs. Shorter disturbances do not show.")


def quiet_once(case, attempts=20):
    if os.environ.get("BENCH_QUIET") != "1":
        return once(case)
    for _ in range(attempts):
        busy, own, start = _busy(), time.process_time(), time.perf_counter()
        row = once(case)
        # A run of a few ticks cannot show contention itself, so watch a little longer.
        time.sleep(max(0.0, 0.1 - (time.perf_counter() - start)))
        wall = time.perf_counter() - start
        foreign = _busy() - busy - row["cpu_ms"] / 1e3 - (time.process_time() - own)
        if not noisy(row) and not noisy(dict(foreign_cpu_s=foreign, wall_ms=wall * 1e3)):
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
    # CPU used by children of a command that times out belongs to that command.
    spin = "import subprocess, sys; subprocess.run([sys.executable, '-c', 'while 1: pass'])"
    row = once(Case("t", "tree", [sys.executable, "-c", spin], timeout=1))
    assert row["output"] == "TIMEOUT" and row["cpu_ms"] > 500, row
    # Contention shows even around runs too short to contain it.
    hog = subprocess.Popen([sys.executable, "-c", "while 1: pass"])
    os.environ["BENCH_QUIET"] = "1"
    try:
        time.sleep(.2)
        quiet_once(Case("t", "short", ["true"], ""), attempts=1)
        raise AssertionError("contention missed")
    except RuntimeError:
        pass
    finally:
        hog.kill()
        hog.wait()
    print("measure.py self-test passed")
