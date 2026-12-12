"""Run from crate root with a clean upstream checkout available as ../upstream."""

import subprocess, shutil, statistics, pathlib, csv, os
from pathlib import Path

base = Path(os.getenv("UPSTREAM", "../upstream"))
bench = Path("examples/temporal_bench.rs")
if not (base / bench).exists():
    shutil.copy(bench, base / bench)
assert (base / bench).read_bytes() == bench.read_bytes()
for folder, features, path in [
    (base, [], "up"),
    (Path("."), [], "off"),
    (Path("."), ["--features", "temporal"], "on"),
]:
    subprocess.run(
        ["cargo", "build", "--release", "--example", "temporal_bench", *features],
        cwd=folder,
        check=True,
    )
    shutil.copy(
        folder / "target/release/examples/temporal_bench", Path("target") / path
    )
with open("validation/bench.csv", "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(
        ["binary", "kind", "states", "iteration", "build_ms", "total_ms", "peak_kib"]
    )
    for size in (10000, 100000):
        configs = [("up", "safety"), ("off", "safety"), ("on", "safety")] + [
            ("on", k) for k in ["dfs", "parallel", "fair", "ltl"]
        ]
        totals = {k: [] for k in configs}
        for i in range(5):
            for binary, kind in configs if i % 2 == 0 else reversed(configs):
                data = subprocess.check_output(
                    ["target/" + binary, kind, str(size)], text=True
                ).split()
                if len(data) == 2:
                    data.insert(0, "")
                out.writerow([binary, kind, size, i, *data])
                totals[binary, kind].append(float(data[1]))
        for k, t in totals.items():
            print(size, k, statistics.median(t), flush=True)
