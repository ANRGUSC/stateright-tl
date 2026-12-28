"""Solve before running any native oracle. Run from integration/symbolic."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
BINARY = Path(os.getenv("CARGO_TARGET_DIR", "target")) / "debug/direct"


def run(folder, alphabet, first, depth):
    source = (HERE / folder / "step.rs").read_text()
    marker = "let mutant = 0u64;"
    if source.count(marker) != 1:
        raise RuntimeError("missing unique mutation site")
    with tempfile.TemporaryDirectory() as tmp:
        step = Path(tmp) / "step.rs"
        for fault in (0, 1):
            step.write_text(source.replace(marker, f"let mutant = {fault}u64;"))
            for backend in ("z3", "manyan", "auto"):
                for d in (first - 1, first, depth):
                    start = time.monotonic()
                    result = json.loads(subprocess.check_output(
                        [BINARY, backend, step, str(alphabet), str(d)], timeout=40))
                    print(folder, fault, backend, d, round(time.monotonic() - start, 3),
                          result, flush=True)
                    if fault and d >= first:
                        inputs = result["inputs"]
                        if not first <= len(inputs) <= d:
                            raise ValueError(result)
                        yield folder, list(map(str, inputs))
                    elif result != {"safe_through": d}:
                        raise ValueError(result)


if __name__ == "__main__":
    witnesses = list(run("raft", 16, 6, 8)) + list(run("malachite", 3, 5, 15))
    for model, inputs in witnesses:
        if model == "raft":
            cmd = ["cargo", "run", "--release", "--locked", "--manifest-path",
                   "direct/raft/Cargo.toml", "--", "fault"]
        else:
            cmd = [sys.executable, HERE / "malachite/check.py", "1"]
        subprocess.run([*cmd, *inputs], check=True)
