"""Exercise file-size failure, SQLite recovery and a missing delegation."""

import tempfile, resource, subprocess, sys, json, os
from pathlib import Path
from guard import run

exe = "target/release/examples/scale"
with tempfile.TemporaryDirectory() as d:
    cmd = [exe, "60000", str(Path(d, "graph.db")), "ltl"]
    bad = subprocess.run(
        [sys.executable, "validation/cgroup.py", d, "128", "10", *cmd],
        capture_output=True,
        text=True,
    )
    assert bad.returncode == 2 and "Inconclusive" in json.loads(bad.stdout)
    assert not Path(cmd[2]).exists()
    for cap in [1024, 1048576, 6291456]:

        def set_limit():
            resource.setrlimit(resource.RLIMIT_FSIZE, (cap, cap))

        v = run(cmd, 128, 60, set_limit)
        print(cap, v, flush=True)
        assert "Inconclusive" in v
    final = run(cmd, 128, 120)
    print("recovery", final)
    assert final["states"] == 60000 and final["verdict"] == "Verified"
