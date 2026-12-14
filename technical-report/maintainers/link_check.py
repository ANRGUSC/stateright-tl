"""Compare the executable example with the four TLC configurations."""

import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
jar = Path(os.environ["TLC_JAR"]).resolve(strict=True)
rust = subprocess.check_output(
    ["sh", str(here / "compare.sh"), str(here.parent.parent), "link"], text=True
)
print(rust, end="")
cases = [
    ("Weak", "Response", False),
    ("Strong", "Response", True),
    ("Strong", "Repeat", False),
    ("Recurring", "Repeat", True),
]
for spec, goal, expected in cases:
    with tempfile.TemporaryDirectory() as d:
        Path(d, "Link.tla").write_bytes((here / "Link.tla").read_bytes())
        Path(d, "Link.cfg").write_text(
            f"SPECIFICATION {spec}\nPROPERTY {goal}\nCHECK_DEADLOCK FALSE\n"
        )
        p = subprocess.run(
            [
                "java",
                "-cp",
                str(jar),
                "tlc2.TLC",
                "-workers",
                "1",
                "-fp",
                "0",
                "-seed",
                "237",
                "Link",
            ],
            cwd=d,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=90,
        )
        if (
            p.returncode == 0
            and "Model checking completed. No error has been found" in p.stdout
        ):
            holds = True
        elif p.returncode == 13 and "Temporal properties were violated" in p.stdout:
            holds = False
        else:
            raise RuntimeError(p.stdout)
        label = f"{spec} {goal} " + ("holds" if holds else "fails")
        if holds != expected or label not in rust.splitlines():
            raise AssertionError((rust, p.stdout))
        print("TLC", label)
