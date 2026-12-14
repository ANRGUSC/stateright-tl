"""Run the Rust assertions and the corresponding eight TLC checks from crate root."""
import itertools
import os
from pathlib import Path
import subprocess
import tempfile

jar = Path(os.environ["TLC_JAR"]).resolve()
subprocess.run(["cargo", "run", "--release", "--features", "temporal",
                "--example", "heartbeat"], check=True)
for partition, timeout, prop in itertools.product(
    ("FALSE", "TRUE"), (1, 2), ("Recovery", "Lasting")
):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "Heartbeat.tla").write_bytes(Path("validation/Heartbeat.tla").read_bytes())
        (root / "Heartbeat.cfg").write_text(
            f"SPECIFICATION Spec\nCONSTANTS Partitions = {partition}\n"
            f"Timeout = {timeout}\nPROPERTY {prop}\n"
        )
        p = subprocess.run(
            ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", "Heartbeat"],
            cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=90,
        )
        holds = prop == "Recovery" or timeout == 2
        if holds:
            ok = p.returncode == 0 and "No error has been found" in p.stdout
        else:
            ok = (p.returncode == 13 and "Temporal properties were violated" in p.stdout
                  and "Back to state" in p.stdout)
        if not ok:
            raise RuntimeError(p.stdout)
        print(partition, timeout, prop, holds, flush=True)
