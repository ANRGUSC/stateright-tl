"""Bounded batches with reproducible numbering and a saved first failing input."""

import itertools, json, sys
from pathlib import Path
from compare import generated, rust
from oracle import oracle


def run(seed, n):
    gen = generated(seed, n)
    checked = holds = 0
    while batch := list(itertools.islice(gen, 4096)):
        for c, v in zip(batch, rust(batch), strict=True):
            if oracle(c) != v:
                Path("oracle_failure.json").write_text(json.dumps(c))
                raise AssertionError((c, v))
            checked += 1
            holds += v
        if checked % 65536 == 0 or checked == n:
            print(seed, checked, holds, "hold", flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]))
