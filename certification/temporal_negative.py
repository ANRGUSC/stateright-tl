"""Mutate the finite claims after producing the candidate proof."""

from pathlib import Path
import json, sys, subprocess, tempfile
from temporal import emit


def rejected(text, expected):
    with tempfile.TemporaryDirectory() as d:
        f = Path(d, "Reject.lean")
        f.write_text(text)
        result = subprocess.run(
            ["lean", str(f)], stdout=subprocess.PIPE, text=True, timeout=120
        )
        if (
            result.returncode != 1
            or "false" not in result.stdout.lower()
            or f"Instance.{expected}" not in result.stdout
        ):
            raise AssertionError(result.stdout[-1200:])
        print("Rejected altered", expected)


data = json.loads(Path(sys.argv[1]).read_text())
s = emit(data)
rejected(
    s.replace("def rounds : List Round := [r0,", "def rounds : List Round := ["),
    "verified",
)
rejected(
    s.replace("def tour : Walk := ⟨[", "def tour : Walk := ⟨[(777,0),"), "nonvacuous"
)
