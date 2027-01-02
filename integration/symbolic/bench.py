"""Run from this folder after a release build. Requires MANYAN and Z3."""

import csv
import json
import os
import random
import statistics
import subprocess
import sys
import time

rng = random.Random(17)
cases = [
    ("raft", 16, 4),
    ("raft", 256, 4),
    ("raft", 1024, 4),
    ("raft", 4096, 1),
    ("raft", 4096, 4),
    ("raft", 64, 16),
    ("reno", 16, 4),
    ("reno", 256, 4),
    ("reno", 1024, 4),
    ("ring", 4, 4),
    ("ring", 12, 4),
    ("ring", 16, 5),
]
# Additional sizes reserved until after the initial calibration.
cases += [
    ("raft", 384, 3),
    ("raft", 768, 5),
    ("reno", 128, 3),
    ("reno", 512, 5),
    ("ring", 8, 5),
    ("ring", 14, 4),
]
for required in ["MANYAN", "Z3"]:
    if not os.getenv(required):
        sys.exit("Set " + required)
writer = csv.writer(sys.stdout, lineterminator="\n")
engines = ["bfs", "manyan", "z3", "auto"]
writer.writerow(
    ["model", "choices", "depth", "variant", "auto_pick", *[e + "_ms" for e in engines]]
)
with open(os.getenv("SRTL_TRIALS", "trials.csv"), "w") as raw:
    trials = csv.writer(raw, lineterminator="\n")
    trials.writerow(
        [
            "engine",
            "model",
            "choices",
            "depth",
            "variant",
            "trial",
            "wall_ms",
            "picked",
            "verdict",
            "inputs",
        ]
    )
    for model, n, k in cases:
        for variant in ["ok", "mutant"]:
            timings = {e: [] for e in engines}
            for trial in range(5):
                for e in rng.sample(engines, len(engines)):
                    cmd = [
                        "target/release/srtl-symbolic",
                        e,
                        model,
                        str(n),
                        str(k),
                        variant,
                        "15000",
                    ]
                    start = time.perf_counter()
                    p = subprocess.run(
                        cmd, stdout=subprocess.PIPE, text=True, timeout=20
                    )
                    wall = 1000 * (time.perf_counter() - start)
                    result = json.loads(p.stdout)
                    expected = {"violation"} if variant == "mutant" else {"safe_through"}
                    if variant == "ok" and e == "auto":
                        expected.add("proved")
                    if result["verdict"] not in expected or p.returncode != int(
                        variant == "mutant"
                    ):
                        raise ValueError((cmd, result))
                    if e == "auto":
                        pick = result["attempts"][-1]["backend"]
                    timings[e].append(wall)
                    trials.writerow(
                        [
                            *cmd[1:-1],
                            trial,
                            round(wall, 6),
                            result["attempts"][-1]["backend"],
                            result["verdict"],
                            result["inputs"],
                        ]
                    )
            writer.writerow(
                [
                    model,
                    n,
                    k,
                    variant,
                    pick,
                    *[round(statistics.median(timings[e]), 3) for e in engines],
                ]
            )
            sys.stdout.flush()
