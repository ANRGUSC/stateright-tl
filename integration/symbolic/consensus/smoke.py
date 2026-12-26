"""Exercise both backends on computed native snapshots, including negative controls."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])
for name in ["raft-n2-d2", "mal-v3-a0-d8"]:
    for fault in [False, True]:
        path = root / (name + ("-fault" if fault else "") + ".json")
        data = json.loads(path.read_text())
        if bool(data["native"]) != fault:
            raise RuntimeError(f"unexpected native outcome for {path}")
        for engine in ["bfs", "auto", "manyan", "z3"]:
            for depth in ([data["depth"], len(data["native"]) - 2] if fault else [data["depth"]]):
                cmd = ["target/release/consensus", engine, path, "30000", str(depth)]
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
                result = json.loads(p.stdout)
                fail = fault and depth == data["depth"]
                want = "violation" if fail else "safe_through"
                picked = "bfs" if engine == "auto" else engine
                if (result["verdict"] != want or p.returncode != int(fail)
                        or result["backend"].lower() != picked):
                    raise RuntimeError((cmd, result))
                print(name, engine, depth, want)
