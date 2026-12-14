"""Kill a running BFS after a committed batch, resume, and check the known result."""

import os, pathlib, sqlite3, subprocess, tempfile, time, sys, resource
from guard import run
from scale import exe

n = int(sys.argv[1])
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d, "data.db")
    cmd = [exe, str(n), str(path)]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE)
    try:
        deadline = time.monotonic() + 30
        while not path.exists() or path.stat().st_size < 1024 * 1024:
            if time.monotonic() > deadline or proc.poll() is not None:
                raise RuntimeError("missed kill window")
            time.sleep(0.02)
    finally:
        proc.kill()
        proc.wait()
    if proc.returncode != -9 or proc.stdout.read():
        raise RuntimeError("unexpected output or exit status")
    db = sqlite3.connect(path)
    head = db.execute("select head from checkpoint").fetchone()[0]
    db.close()
    assert 0 < head < n
    print("checkpoint", head, flush=True)
    v = run(cmd, 96, 600)
    print(
        v,
        resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "KiB",
        path.stat().st_size,
        "bytes",
    )
    assert v["states"] == n and v["edges"] == 2 * n and v["verdict"] == "Verified"
