"""TLC universal batches for positive graphs and independent fair-word audits for negative graphs."""

import concurrent.futures, os, sys, subprocess, json, tempfile, re
from pathlib import Path
from compare import JAR, BIN, case, tla_set
from oracle import oracle


def model(i, op):
    edges = [
        (s, k, t)
        for s in range(3)
        for k in range(2)
        for t in range(3)
        if i >> (s * 6 + k * 3 + t) & 1
    ]
    return case(str(i), edges, [2], fair=[(False, 0), (True, 1)], op=op)


def group(n):
    ids = [(j * 7919 + 237) % (1 << 18) for j in range(n)]
    for op, batch in [("F", ids[::2]), ("GF", ids[1::2])]:
        result = {True: [], False: []}
        for offset in range(0, len(batch), 1024):
            cases = [model(i, op) for i in batch[offset : offset + 1024]]
            lines = "".join(json.dumps(c) + "\n" for c in cases)
            output = subprocess.run(
                [BIN],
                input=lines,
                text=True,
                env={**os.environ, "EMIT_WORD": "1"},
                stdout=subprocess.PIPE,
                check=True,
            ).stdout
            for c, line in zip(cases, output.splitlines(), strict=True):
                v = json.loads(line)
                i = int(c["name"])
                if (v == "Verified") != oracle(c):
                    raise AssertionError(c)
                if v == "Verified":
                    result[True].append(str(i))
                else:
                    w = [s * 3 + (2 if k is None else k) for s, k in v["word"]]
                    if not 0 <= v["entry"] < len(w):
                        raise ValueError(v)
                    result[False].append(
                        f"<<{i},{v['entry']+1},<<{','.join(map(str,w))}>>>>"
                    )
        for holds, items in result.items():
            for j in range(0, len(items), 512):
                yield op, holds, items[j : j + 512]


def module(op, holds, items):
    initial = tla_set(items)
    common = r"""---- MODULE Branch ----
EXTENDS Integers, Sequences
VARIABLES tag,x,a,b
vars == <<tag,x,a,b>>
Has(i,s,k,t) == (i \div (2^(6*s+3*k+t))) % 2 = 1
"""
    if holds:
        target = "<>(x=2)" if op == "F" else "[]<>(x=2)"
        return common + rf"""
Init == tag \in {initial} /\ x=0 /\ a=0 /\ b=FALSE
Act(k) == UNCHANGED tag /\ x' \in 0..2 /\ Has(tag,x,k,x') /\ a'=k /\ b'= ~b
Next == Act(0) \/ Act(1) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Act(0)) /\ SF_vars(Act(1))
Goal == {target}
====
"""
    refute = "[](S # 2)" if op == "F" else "<>[](S # 2)"
    return common + rf"""
Init == tag \in {initial} /\ x=1 /\ a=0 /\ b=FALSE
W == tag[3]
Pos == IF x=Len(W) THEN tag[2] ELSE x+1
S == W[x] \div 3
T == W[Pos] \div 3
K == W[x] % 3
Valid == (x=1 => S=0) /\ (IF K=2 THEN S=T ELSE Has(tag[1],S,K,T))
Enabled(k) == \E t \in 0..2 : Has(tag[1],S,k,t)
Step == UNCHANGED <<tag,a>> /\ x'=Pos /\ b'= ~b
Spec == Init /\ [][Step]_vars /\ WF_vars(Step)
Goal == /\ []Valid
        /\ ([]<>(~Enabled(0) \/ K=0))
        /\ (([]<>Enabled(1)) => ([]<>(K=1)))
        /\ {refute}
====
"""


def run(job):
    op, holds, items = job
    source = module(*job)
    with tempfile.TemporaryDirectory() as d:
        Path(d, "Branch.tla").write_text(source)
        Path(d, "Branch.cfg").write_text(
            "SPECIFICATION Spec\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n"
        )
        r = subprocess.run(
            [
                "java",
                # TLC extracts standard modules here; isolate concurrent runs.
                f"-Djava.io.tmpdir={d}",
                "-XX:TieredStopAtLevel=1",
                "-XX:+UseSerialGC",
                "-Xmx384m",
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
                "Branch",
            ],
            cwd=d,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=150,
        )
        found = re.search(r"([0-9,]+) distinct states found", r.stdout)
        if (
            r.returncode
            or "Model checking completed. No error has been found" not in r.stdout
            or not found
            or int(found[1].replace(",", "")) < len(items)
        ):
            Path(
                f"failed-{op}-{holds}-{items[0].split(',')[0].strip('<')}.tla"
            ).write_text(source)
            raise AssertionError((op, holds, r.stdout[-1800:]))
    return len(items)


if __name__ == "__main__":
    n = int(sys.argv[1])
    assert 1 < n <= 1 << 18
    jobs = list(group(n))
    total = yes = 0
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv("JOBS", "5"))) as pool:
        for (op, holds, _), k in zip(jobs, pool.map(run, jobs), strict=True):
            total += k
            yes += k * holds
            print(op, holds, k, total, yes, flush=True)
    assert total == n
