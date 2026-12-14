"""Require the kernel to reject each changed certificate, with a passing baseline."""

import copy, json, subprocess, sys, tempfile
from pathlib import Path
from check import emit


def run(source, expected=None):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d, "Negative.lean")
        path.write_text(source)
        r = subprocess.run(
            ["lean", str(path)],
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if expected is None:
            if r.returncode or "sorryAx" in r.stdout:
                raise RuntimeError(r.stdout)
        else:
            line = next(
                i
                for i, s in enumerate(source.splitlines(), 1)
                if s.startswith("theorem " + expected + " ")
            )
            if (
                not r.returncode
                or f":{line}:" not in r.stdout
                or "false" not in r.stdout.lower()
            ):
                raise AssertionError(r.stdout)
            print("rejected", expected)


data = json.loads(Path(sys.argv[1]).read_text())
run(emit(data))
for fault in ("rank", "root", "edge", "loop"):
    altered = copy.deepcopy(data)
    clean, loss = altered["runs"]
    if fault == "rank":
        clean["rank"][0] = 0
        run(emit(altered), "desc")
    if fault == "root":
        clean["graph"]["initial"].pop()
        run(emit(altered), "transitionAgreement")
    if fault == "edge":
        clean["graph"]["edges"][0].pop()
        run(emit(altered), "transitionAgreement")
    if fault == "loop":
        t = loss["trace"]
        s = t["cycle"][0][0]
        loss["graph"]["states"][s]["lost"] = 0
        loss["graph"]["states"][s]["votes"] = 3
        loss["graph"]["states"][s]["recorded"] = 0
        run(emit(altered), "bad")
