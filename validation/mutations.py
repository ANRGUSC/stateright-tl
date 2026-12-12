"""Test Rust faults and independently check the emitted graph semantics in TLC."""

from compare import tlc
import concurrent.futures, json, csv, subprocess, sys

binary = sys.argv[1] if len(sys.argv) > 1 else "target/debug/examples/mutations"
data = subprocess.check_output([binary], text=True)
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
        if name.endswith("-Clean"):
            assert not any(detected)
        elif not name.startswith("commit-"):
            assert any(detected)
        out.writerow([name, *map(int, detected + reference)])
