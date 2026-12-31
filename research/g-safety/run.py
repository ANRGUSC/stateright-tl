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
    commands = [("stock", paired, "stock"), ("fast", paired, "fast"),
                ("blood", tmp / "blood-time", "safety"),
                ("upstream", HERE / "up/target/release/direct", "direct")]
    reports = {}
    # Counterbalance order using a second block in reverse.
    for engine, binary, mode in commands + commands[::-1]:
        with path.open("rb") as source:
            output = subprocess.check_output([binary, mode], stdin=source, timeout=240)
        if engine == "upstream":
            rows = [list(map(int, r.split())) for r in output.splitlines()]
            assert [r[0] for r in rows] == list(range(4))
            block = dict(warmup_ns=rows[0][1:], trials_ns=[r[1:] for r in rows[1:]])
        else:
            block = large.parse(output, labels)
        reports.setdefault(engine, []).append(block)
    medians = {}
    for engine, blocks in reports.items():
        keys = ("bfs_ns", "unique_states") if engine == "upstream" else large.STAGES
        samples = [r for b in blocks for r in b["trials_ns"]]
        medians[engine] = dict(zip(keys, map(median, zip(*samples))))
    summary = dict(model=name, states=len(labels), edges=sum(map(len, g["edges"])),
                   safe_through=not bool(g["native"]), depth=g["depth"], medians=medians,
                   input_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    print("PAIRED", json.dumps(summary), flush=True)
    result = dict(**summary, timings=reports, stage_order=large.STAGES)
    print("SAMPLES", json.dumps(result), flush=True)
    return result


if __name__ == "__main__":
    field.PIN = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    large.build, large.compare = build, compare
    field.main()
