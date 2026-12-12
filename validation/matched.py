"""From the crate root, run each query in a fresh Linux process. CSV on stdout."""
import csv
import statistics
import subprocess
import sys

queries = [(op, fair) for op in ("special", "F", "GF") for fair in ("none", "wf")]
subprocess.run(["cargo", "build", "--release", "--features", "temporal",
                "--example", "matched"], check=True)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["states", "query", "fairness", "round", "build_ms", "check_ms", "peak_kib"])
for size in (10000, 100000):
    runs = {q: [] for q in queries}
    # Rotate the order so each query occupies each position once.
    for i in range(len(queries)):
        for q in queries[i:] + queries[:i]:
            row = subprocess.check_output(
                ["target/release/examples/matched", str(size), *q], text=True
            ).split()
            out.writerow([size, *q, i, *row])
            runs[q].append(list(map(float, row)))
    for q, rows in runs.items():
        print(size, *q, *map(statistics.median, zip(*rows)), file=sys.stderr)
