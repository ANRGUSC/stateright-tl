"""Use pinned Sanguine exporters, oracle and timing parser with research binaries."""
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "blood-bench/pilot"))
import field
import large


def build(src, tmp):
    subprocess.run(["blood", "build", "--release", "--frozen", "bench.protocol.main",
                    "-o", tmp / "blood-time"], cwd=field.ROOT, check=True)


def compare(name, g, tmp):
    labels = large.safe_labels(g)
    path = tmp / "large-table.txt"
    with path.open("w", encoding="ascii") as f:
        f.write(str(len(labels)))
        for bad, row in zip(g["bad"], g["edges"]):
            f.write(f" {int(not bad)} {len(row)}")
            if row:
                f.write(" " + " ".join(map(str, row)))
    paired = HERE / "target/release/paired"
    expected = [not any(g["bad"])] * 3 + [
        all(i not in row for i, row in enumerate(g["edges"])),
        not g["bad"][0], not g["bad"][0]]
    assert not g["bad"][0]  # F safe holds at time zero on this corpus
    results = {}
    for engine, binary in [("srtl", paired), ("sanguine", tmp / "blood-time")]:
        with path.open("rb") as source:
            output = subprocess.check_output([binary, "plans"], stdin=source, timeout=300)
        rows = [list(map(int, r.split())) for r in output.splitlines()]
        assert len(rows) == 96
        data = {(k,r,p): (ns,ok) for k,r,p,ns,ok in rows}
        report = {}
        for k, query in enumerate(["atom","and","never","edge","initial","fallback"]):
            trials = []
            for rep in range(8):
                pair = [data[k,rep,p] for p in (0,1)]
                assert all(ok == expected[k] and ns > 0 for ns,ok in pair), (name,query,pair)
                trials.append([x[0] for x in pair])
            report[query] = dict(ok=expected[k], warmups=trials[:2], ns=trials[2:],
                                 median_ns=list(map(median,zip(*trials[2:]))))
        results[engine] = report
        print("PLANS", json.dumps(dict(name=name, engine=engine, report=report)), flush=True)
    return dict(results=results, input_sha256=hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    field.PIN = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    large.build, large.compare = build, compare
    field.main()
