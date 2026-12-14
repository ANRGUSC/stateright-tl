"""Run the separation experiment from any directory. Argument is a PR 94 checkout."""

from pathlib import Path
import os
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
jar = Path(os.environ["TLC_JAR"]).resolve(strict=True)
pr = Path(sys.argv[1]).resolve()
rev = "6805536782f94639179e271ea56934424d7a2c3f"
if (
    subprocess.check_output(["git", "-C", pr, "rev-parse", "HEAD"], text=True).strip()
    != rev
):
    raise ValueError("expected PR 94 at " + rev)
subprocess.run(
    ["git", "-C", pr, "diff", "--exit-code", "HEAD", "--", "src", "Cargo.toml"],
    check=True,
)


def rust(repo, engine):
    return subprocess.check_output(["sh", here / "compare.sh", repo, engine], text=True)


print(rust(pr, "stack"), end="")
table = rust(pr, "patterns")
if table != (here / "patterns.csv").read_text() or len(table.splitlines()) != 97:
    raise ValueError("PR 94 matrix differs from recorded outcomes")
print("PR 94   96 paired queries agree on BFS and DFS")
result = rust(here.parent.parent, "stable")
print(result, end="")
for relapse in [False, True]:
    if (
        f"relapse={str(relapse).lower()} GF=true FG={str(not relapse).lower()}"
        not in result.splitlines()
    ):
        raise ValueError(result)
    for goal in ["Recur", "Stable"]:
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Agreement.tla").write_bytes((here / "Agreement.tla").read_bytes())
            Path(d, "Agreement.cfg").write_text(
                f"CONSTANT Relapse = {str(relapse).upper()}\nSPECIFICATION Spec\nPROPERTY {goal}\nCHECK_DEADLOCK FALSE\n"
            )
            proc = subprocess.run(
                [
                    "java",
                    "-cp",
                    jar,
                    "tlc2.TLC",
                    "-workers",
                    "1",
                    "-fp",
                    "0",
                    "-seed",
                    "237",
                    "Agreement",
                ],
                cwd=d,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=90,
            )
            if (
                proc.returncode == 0
                and "Model checking completed. No error has been found" in proc.stdout
            ):
                holds = True
            elif (
                proc.returncode == 13
                and "Temporal properties were violated" in proc.stdout
            ):
                holds = False
            else:
                raise RuntimeError(proc.stdout)
            if holds != (goal == "Recur" or not relapse):
                raise AssertionError(proc.stdout)
            print("TLC", relapse, goal, holds)
