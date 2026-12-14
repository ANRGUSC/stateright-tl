"""Test Rust faults and independently check the emitted graph semantics in TLC."""

from compare import tlc
import concurrent.futures, json, csv, subprocess, sys

data = subprocess.check_output(["target/debug/examples/mutations"], text=True)
groups = [json.loads(line) for line in data.splitlines()]
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(
    ["case", "legacy_safety", "raw_FG", "fair_FG", "tlc_safety", "tlc_raw", "tlc_fair"]
)
with concurrent.futures.ThreadPoolExecutor(5) as pool:
    for cases in groups:
        detected = [c["detected"] for c in cases]
        reference = [not ok for ok in pool.map(tlc, cases)]
        name = cases[0]["name"]
        assert reference == detected, (name, detected, reference)
        assert any(detected) != name.endswith("-Clean")
        out.writerow([name, *map(int, detected + reference)])
