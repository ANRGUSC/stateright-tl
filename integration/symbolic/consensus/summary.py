"""Validate the full measurement matrix and summarize uncensored medians."""
import csv
import json
import statistics
import sys
from collections import defaultdict
from pathlib import Path

rows = defaultdict(lambda: defaultdict(list))
with Path(__file__).with_name("trials.csv").open() as f:
    for r in csv.DictReader(f):
        rows[(r["case"], int(r["depth"]))][r["request"]].append(r)
engines = ["bfs", "auto", "manyan", "z3"]
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow(["case","depth","states","edges","expected","native_ms"] +
                [e+suffix for e in engines for suffix in ("_completed","_ms")])
for (name,depth), group in sorted(rows.items()):
    ref = group["bfs"][0]
    result = [name, depth, ref["states"],ref["edges"],ref["expected"],ref["native_ms"]]
    for engine in engines:
        trials=group[engine]
        assert sorted(t["trial"] for t in trials)==["0","1","2"]
        times=[]
        for t in trials:
            assert t["selected"].lower()==("bfs" if engine=="auto" else engine)
            assert all(t[k]==ref[k] for k in ["states","edges","expected"])
            if t["verdict"]=="unknown":
                assert engine in ["manyan","z3"] and t["diagnostic"]
                continue
            assert t["verdict"]==ref["expected"]
            assert bool(json.loads(t["path"]))==(t["verdict"]=="violation")
            times.append(float(t["check_ms"]))
        result.extend([len(times),statistics.median(times) if len(times)==3 else ""])
    writer.writerow(result)
