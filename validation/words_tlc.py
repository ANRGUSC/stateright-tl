"""Batch disjoint deterministic words with a unique fair behavior modulo stutter."""

import concurrent.futures, os, subprocess, sys, tempfile, re
from pathlib import Path
from compare import JAR, OPS, rust, case, tla_set


def task(group, expect_failure=False):
    op, positive, ids = group
    prop = OPS[op]
    if not positive:
        prop = f"~({prop})"
    update = {
        "U": r"pending /\ P /\ ~Q",
        "W": r"pending /\ P /\ ~Q",
        "R": r"pending /\ ~P /\ Q",
    }.get(op, "pending")
    module = rf"""---- MODULE Words ----
EXTENDS Integers
VARIABLES id, x, pending
vars == <<id,x,pending>>
P == (id \div (2^x)) % 2 = 1
Q == (id \div (2^(x+7))) % 2 = 1
Init == id \in {tla_set(ids)} /\ x = 0 /\ pending = TRUE
Step == UNCHANGED id /\ x' = (IF x=6 THEN 2 ELSE x+1) /\ pending'=({update})
Spec == Init /\ [][Step]_vars /\ WF_vars(Step)
Goal == {prop}
====
"""
    with tempfile.TemporaryDirectory() as d:
        Path(d, "Words.tla").write_text(module)
        Path(d, "Words.cfg").write_text(
            "SPECIFICATION Spec\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n"
        )
        r = subprocess.run(
            [
                "java",
                # TLC extracts standard modules here; isolate concurrent runs.
                f"-Djava.io.tmpdir={d}",
                "-XX:TieredStopAtLevel=1",
                "-XX:+UseSerialGC",
                "-Xmx512m",
                "-cp",
                str(JAR),
                "tlc2.TLC",
                "-fp",
                "0",
                "-seed",
                "237",
                "-workers",
                "1",
                "-cleanup",
                "Words",
            ],
            cwd=d,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=180,
        )
        if expect_failure:
            if not r.returncode or not (
                "Temporal properties were violated" in r.stdout
                or re.search(r"Error: Invariant .* is violated", r.stdout)
            ):
                raise AssertionError(("missed inverted control", op, r.stdout[-1200:]))
            return 0
        found = re.search(r"([0-9,]+) distinct states found", r.stdout)
        if (
            r.returncode
            or "Model checking completed. No error has been found" not in r.stdout
            or not found
            or int(found[1].replace(",", "")) < 7 * len(ids)
        ):
            Path(f"failed-{op}-{positive}-{ids[0]}.tla").write_text(module)
            raise AssertionError((op, positive, r.stdout[-2000:]))
        return len(ids)


def groups(n):
    edges = [(x, 0, x + 1 if x < 6 else 2) for x in range(7)]
    ids = [(i * 7919 + 237) % 16384 for i in range(n)]
    for op in OPS:
        if op == "action":
            continue
        cases = [
            case(
                str(i),
                edges,
                [x for x in range(7) if i >> x & 1],
                q=[x for x in range(7) if i >> (x + 7) & 1],
                op=op,
                fair=[(False, 0)],
            )
            for i in ids
        ]
        part = {True: [], False: []}
        for i, v in zip(ids, rust(cases), strict=True):
            part[v].append(i)
        for positive, items in part.items():
            for start in range(0, len(items), 2000):
                yield op, positive, items[start : start + 2000]


if __name__ == "__main__":
    n = int(sys.argv[1])
    assert 0 < n <= 16384
    total = held = 0
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv("JOBS", "4"))) as pool:
        jobs = list(groups(n))
        # With both atoms true at every position, all 11 goals hold.
        controls = [(op, False, [16383]) for op in OPS if op != "action"]
        list(pool.map(task, controls, [True] * len(controls)))
        for (op, positive, _), m in zip(jobs, pool.map(task, jobs), strict=True):
            total += m
            held += positive * m
            print(op, positive, m, total, held, flush=True)
    assert total == 11 * n
