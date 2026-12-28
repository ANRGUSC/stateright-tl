"""Differential run of the scalar scheduler and pinned Malachite drivers."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "consensus/malachite"))
import exports


def check(fault, inputs):
    source = (HERE / "step.rs").read_text()
    marker = "let mutant = 0u64;"
    if source.count(marker) != 1:
        raise RuntimeError("missing unique mutation site")
    if fault:
        source = source.replace(marker, "let mutant = 1u64;")
    exports.TARGET.mkdir(parents=True, exist_ok=True)
    generated = exports.TARGET / f"step-{fault}.rs"
    if not generated.exists() or generated.read_text() != source:
        generated.write_text(source)
    os.environ["MAL_STEP"] = str(generated)
    binary = exports.build(bool(fault))
    subprocess.run([binary, str(fault), *inputs], check=True)


if __name__ == "__main__":
    exports.TARGET = Path(os.getenv("MAL_TARGET", HERE.parents[3] / "target/direct-mal")).resolve()
    exports.HERE = HERE
    if len(sys.argv) == 1:
        for mode in (0, 1):
            check(mode, [])
    elif sys.argv[1] in ("0", "1"):
        check(int(sys.argv[1]), sys.argv[2:])
    else:
        raise SystemExit("usage: check.py [0|1 [inputs ...]]")
