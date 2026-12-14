"""Run one release process per row for independent high-water measurements on Linux."""

import json, os, subprocess, sys, tempfile, resource, pathlib
from guard import run

exe = "target/release/examples/scale"


def measure(n, worker):
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d, "data.db")
        args = [exe, str(n)] + (["ram", worker] if worker != "disk" else [str(path)])
        data = run(args, 2048, 300)
        if not isinstance(data, dict) or data.get("verdict") != "Verified":
            raise RuntimeError(data)
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(
            f"{n},{worker},{data['ms']},{rss},{path.stat().st_size if path.exists() else 0}"
        )


if __name__ == "__main__":
    if len(sys.argv) > 2:
        measure(int(sys.argv[1]), sys.argv[2])
    else:
        print("states,workers,ms,rss_KiB,db_bytes", flush=True)
        for worker in ("1", "2", "4", "8", "16", "32", "disk"):
            subprocess.run([sys.executable, __file__, sys.argv[1], worker], check=True)
