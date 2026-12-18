"""Compare shared labeled transition systems in Rust and real TLC processes."""

import re, json, os, subprocess, tempfile, pathlib, concurrent.futures, sys
from pathlib import Path

JAR = Path(os.environ.get("TLC_JAR", "../tla2tools.jar")).resolve()
BIN = os.environ.get("FINITE", "target/debug/examples/finite")


def case(name, edges, p, init=(0,), **kw):
    return dict(name=name, edges=edges, p=p, init=init, **kw)


def basic():
    return [
        case("terminal", [], []),
        case("init", [], [0]),
        case("exit", [(0, 0, 1)], [1]),
        case("cycle", [(0, 0, 2), (2, 1, 0), (0, 0, 1)], [1]),
        case("join", [(0, 0, 1), (0, 1, 2), (1, 2, 3), (2, 3, 3)], [1]),
        case("roots", [(2, 0, 2)], [0], (0, 2)),
    ]


def tla_set(values):
    return "{" + ",".join(map(str, values)) + "}"


def fairness():
    es = [(0, 0, 2), (2, 0, 0), (0, 1, 1)]
    return [
        case("flapping", es, [1], fair=[(strong, 1), (False, 0)])
        for strong in (True, False)
    ] + [
        case("continuous", [(0, 0, 0), (0, 1, 1)], [1], fair=[(False, 1)]),
        case("disabled", [(0, 1, 0)], [1], fair=[(True, 2)]),
        case("subcycle", es + [(2, 3, 2)], [1], fair=[(True, 1), (False, 3)]),
        case("two", [(0, 1, 2), (2, 2, 1)], [1], fair=[(False, 1), (False, 2)]),
    ]


OPS = {
    "F": "<>P",
    "G": "[]P",
    "FG": "<>[]P",
    "GF": "[]<>P",
    "lead": "P ~> Q",
    "nested": "([]<>P) => (<>[]Q)",
    "choice": r"[](<>P \/ <>Q)",
    "response": "[](P => <>[]Q)",
    "U": r"<>(pending /\ Q)",
    "W": r"~<>(pending /\ ~P /\ ~Q)",
    "R": r"~<>(pending /\ ~Q)",
    "action": "[]<><<Act({})>>_vars",
}


def generated(seed, n):
    import random

    r = random.Random(seed)
    for i in range(n):
        states = list(range(r.randint(1, 6)))

        def pick():
            return [v for v in states if r.getrandbits(1)]

        edges = [
            (u, r.randrange(3), v) for u in states for v in states if r.random() < 0.32
        ]
        if edges and r.getrandbits(1):
            u, k, v = r.choice(edges)
            edges.append((u, (k + 1) % 3, v))
        fair = [(bool(r.getrandbits(1)), k) for k in range(3) if r.random() < 0.5]
        yield case(
            f"seed{seed}-{i}",
            edges,
            pick(),
            pick() or [0],
            q=pick(),
            label=r.randrange(3),
            fair=fair,
            op=r.choice(list(OPS)),
        )


def module(c):
    op = c.get("op", "F")
    goal = OPS[op].format(c.get("label", 0))
    update = {
        "U": r"pending /\ P /\ ~Q",
        "W": r"pending /\ P /\ ~Q",
        "R": r"pending /\ ~P /\ Q",
    }.get(op, "pending")
    fairness = "".join(
        r" /\ %s_vars(Act(%d))" % ("SF" if sf else "WF", label)
        for sf, label in c.get("fair", [])
    )
    if c.get("terminal"):
        fairness += r" /\ WF_vars(Next)"
    if c.get("impossible"):
        fairness += r" /\ []<>(x=999)"
    edges = tla_set("<<%d,%d,%d>>" % tuple(e) for e in c["edges"])
    return rf"""---- MODULE Check ----
VARIABLES x, a, b, pending
vars == <<x,a,b,pending>>
P == x \in {tla_set(c['p'])}
Q == x \in {tla_set(c.get('q',[]))}
Edges == {edges}
Init == x \in {tla_set(c['init'])} /\ a = 0 /\ b = FALSE /\ pending = TRUE
Step(e) == x=e[1] /\ x'=e[3] /\ a'=e[2] /\ b'= ~b /\ pending'= ({update})
Next == UNCHANGED vars \/ (\E e \in Edges : Step(e))
Act(k) == \E e \in Edges : e[2]=k /\ Step(e)
Spec == Init /\ [][Next]_vars{fairness}
Goal == {goal}
====
"""


def tlc(c):
    with tempfile.TemporaryDirectory() as d:
        Path(d, "Check.tla").write_text(module(c))
        Path(d, "Check.cfg").write_text(
            "SPECIFICATION Spec\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n"
        )
        r = subprocess.run(
            [
                "java",
                # TLC extracts standard modules here; isolate concurrent runs.
                f"-Djava.io.tmpdir={d}",
                "-XX:TieredStopAtLevel=1",
                "-XX:+UseSerialGC",
                "-Xmx180m",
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
                "Check",
            ],
            cwd=d,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=60,
        )
        if (
            r.returncode == 0
            and "Model checking completed. No error has been found" in r.stdout
        ):
            return True
        if "Temporal properties were violated" in r.stdout or re.search(
            r"Error: Invariant .* is violated", r.stdout
        ):
            return False
        raise RuntimeError((c, r.returncode, r.stdout[-1900:]))


def rust(cases):
    lines = "".join(json.dumps(c) + "\n" for c in cases)
    proc = subprocess.run(
        [BIN], input=lines, text=True, stdout=subprocess.PIPE, check=True
    )
    for line in proc.stdout.splitlines():
        v = json.loads(line)
        if v == {"Inconclusive": "NoFairBehavior"}:
            yield "NoFairBehavior"
        elif v == "Verified":
            yield True
        elif "Violated" in v:
            yield False
        else:
            raise RuntimeError(v)


def shrink(c):
    for key in ("edges", "fair", "init", "p", "q"):
        for i in reversed(range(len(c.get(key, [])))):
            if key == "init" and len(c[key]) == 1:
                break
            smaller = {**c, key: c[key][:i] + c[key][i + 1 :]}
            if next(rust([smaller])) != tlc(smaller):
                c = smaller
    return c


def compare(cases):
    results = list(rust(cases))
    assert len(results) == len(cases)
    with concurrent.futures.ThreadPoolExecutor(int(os.getenv("JOBS", "6"))) as pool:
        for start in range(0, len(cases), 60):
            batch = cases[start : start + 60]
            for c, v, w in zip(batch, results[start:], pool.map(tlc, batch)):
                if v != w:
                    small = shrink(c)
                    Path("discrepancy.json").write_text(json.dumps(small))
                    raise AssertionError((c, v, w, small))
            print(min(len(cases), start + 60), "agree", flush=True)
    print(len(cases), "agree,", sum(results), "hold", flush=True)


if __name__ == "__main__":
    compare(
        basic()
        + fairness()
        + list(generated(237, int(sys.argv[1]) if len(sys.argv) > 1 else 12))
    )
