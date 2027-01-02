"""Linux. Measure aggregate worker CPU and separately sample process-group RSS."""
import csv
import json
import os
import random
import resource
import subprocess
import sys
import time
from pathlib import Path
from validate_portfolio import binary, build


def cpu_ms():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (r.ru_utime + r.ru_stime) * 1000


def rss_mib(group):
    pages = 0
    for pid in os.listdir("/proc"):
        if pid.isdigit():
            try:
                stat = Path("/proc", pid, "stat").read_text().rsplit(")", 1)[1].split()
                if int(stat[2]) == group:
                    pages += int(stat[21])
            except (OSError, IndexError, ValueError):
                continue
    return pages * os.sysconf("SC_PAGE_SIZE") / 2**20


def measure(policy, case, sample):
    before = cpu_ms()
    start = time.perf_counter_ns()
    peak = 0
    with subprocess.Popen([binary, policy, *case], stdout=subprocess.PIPE,
                          start_new_session=True) as p:
        if sample:
            while p.poll() is None:
                peak = max(peak, rss_mib(p.pid))
                time.sleep(.0002)
        out = p.communicate()[0]
        assert p.returncode == 0
    wall = (time.perf_counter_ns() - start) / 1e6
    cost = cpu_ms() - before
    result = json.loads(out)
    expected = ["violation"] if case[-1] in ("late", "mutant") else ["bounded", "proved"]
    assert result["status"] in expected, result
    return [result["route"], result["status"], result["reason"], wall, cost, peak]


if __name__ == "__main__":
    build()
    rng = random.Random(123)
    w = csv.writer(sys.stdout)
    w.writerow("mem model n variant rep policy winner status reason wall cpu rss".split())
    for mem in (0, 1):
        for rep in range(5 if mem else 7):
            cases = [(m, n, v) for m in ("raft", "reno") for n in ("512", "2048")
                     for v in ("ok", "gap", "late", "mutant")]
            rng.shuffle(cases)
            for model, n, v in cases:
                for policy in rng.sample(["baseline", "portfolio", "auto"], 3):
                    values = measure(policy, [model, n, "6", v], mem)
                    w.writerow([mem, model, n, v, rep, policy, *values])
                    sys.stdout.flush()
