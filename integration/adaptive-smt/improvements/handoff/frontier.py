"""Hand a BFS frontier to bounded model checking.

    python3 frontier.py allocation 10 10 --method table --k 3

BFS closes every state within k steps and checks each one. Z3 then starts from the states
at distance exactly k and covers steps k+1..D. Nothing is lost: a violation whose shortest
path has m <= k steps was seen by BFS, and one with k < m <= D passes, on that shortest
path, through a state at distance exactly k with m-k <= D-k steps still to go.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "engine"), str(HERE.parents[1] / "extraction")]
BIN = HERE.parents[3] / "target/handoff/cargo/release/frontier"
EXTRACTED = ("raft", "reno")


def native(cmd, scope, *rest):
    name, n, _, mutant = scope
    return list(map(str, [BIN, cmd, name, n, int(mutant), *rest]))


class Bounded:
    """The two existing symbolic models behind one interface."""
    def __init__(self, scope):
        import z3
        self.z = z3
        if scope[0] in EXTRACTED:
            from run import Extracted
            self.m = Extracted(scope)
            self.start = {k: z3.Const(f"start_{k}", v.sort()) for k, v in self.m.state.items()}
            self.fields = [z3.If(v, z3.BitVecVal(1, 64), z3.BitVecVal(0, 64)) if z3.is_bool(v) else v
                           for v in self.start.values()]
        else:
            from hybrid import Region
            self.m = Region(scope)
            self.fields = [self.m.phase, *self.m.data]
        self.extracted = scope[0] in EXTRACTED
        self.s = self.m.s = z3.SolverFor("QF_BV")      # drops the original initial state
        self.s.set(random_seed=0)

    def begin(self, states, encoding):
        z = self.z
        if self.extracted:
            self.m.state = dict(self.start)
        else:
            self.m.frontier = {s[0] for s in states}
        def const(f, v):
            return z.BitVecVal(v, f.size())
        self.exact = lambda: z.Or(*(z.And(*(f == const(f, v) for f, v in zip(self.fields, s)))
                                    for s in states))
        if encoding == "or":
            self.s.add(self.exact())
        elif encoding == "table":
            # state = table[index], one shared if-then-else tree per field
            bits = max(1, (len(states) - 1).bit_length())
            index = z.BitVec("index", bits)
            for f, column in zip(self.fields, zip(*states)):
                row = [const(f, v) for v in column + column[-1:] * (2**bits - len(states))]
                keys = [r.as_long() for r in row]
                for b in range(bits):
                    pick, pairs = z.Extract(b, b, index) == 1, list(zip(row[::2], row[1::2], keys[::2], keys[1::2]))
                    memo = {}
                    keys = [p if p == q else (b, p, q) for _, _, p, q in pairs]
                    row = [x if p == q else memo.setdefault((p, q), z.If(pick, y, x)) for x, y, p, q in pairs]
                self.s.add(f == row[0])
        else:       # box: an over-approximation by constant bits and unsigned bounds
            assert encoding == "box"
            for f, column in zip(self.fields, zip(*states)):
                ones, top = column[0], 2**f.size() - 1
                zeros = ones ^ top
                for v in column:
                    ones, zeros = ones & v, zeros & ~v
                self.s.add(f & const(f, ones | zeros) == const(f, ones),
                           z.UGE(f, const(f, min(column))), z.ULE(f, const(f, max(column))))

    def advance(self):
        self.m.extend()
        if self.extracted:
            return self.z.Or(self.m.bad, self.z.Not(self.m.defined))
        return self.m.bad()


def handoff(scope, k, encoding, visited=False, ms=20000):
    depth = scope[2]
    # BFS runs while this process loads Z3.
    p = subprocess.Popen(native("visited" if visited else "frontier", scope, k), stdout=subprocess.PIPE, text=True)
    m = Bounded(scope)
    lines = p.communicate()[0].splitlines()
    assert p.returncode == 0
    status, info = lines[0].split(" ", 1)
    if status == "FAIL":
        return dict(result="VIOLATION", by="bfs", actions=json.loads(info))
    seen, last = map(int, info.split())
    states = [tuple(map(int, x.split())) for x in lines[1:]]
    known = dict(states=seen, handed=len(states), spurious=0)
    if not last:
        return dict(result="SAFE_UNBOUNDED", by="bfs", **known)
    begun = time.perf_counter()
    m.begin(states, encoding)
    z, tight = m.z, encoding != "box"
    m.s.set(timeout=ms)
    for _ in range(depth - k):
        bad = m.advance()
        while True:
            m.s.push()
            m.s.add(bad)
            r = m.s.check()
            if r == z.unknown:
                return dict(result="UNKNOWN", **known)
            if r == z.unsat:
                m.s.pop()
                m.s.add(z.Not(bad))
                break
            model = m.s.model()
            def val(e):
                return model.eval(e, model_completion=True).as_long()
            start, tail = tuple(map(val, m.fields)), list(map(val, m.m.actions))
            if start in states:
                prefix = subprocess.check_output(native("path", scope, k, *start), text=True)
                return dict(result="VIOLATION", by="smt", actions=json.loads(prefix) + tail, **known)
            # Never reported: the box admitted a state BFS did not list. Go exact.
            assert not tight, "exact encoding produced an unlisted state"
            known["spurious"] += 1
            m.s.pop()
            m.s.add(m.exact())
            tight = True
    return dict(result="BOUNDED_SAFE", by="smt", **known, smt_ms=round((time.perf_counter() - begun) * 1e3))


def bfs_answer(out):
    status, info = out.strip().split(" ", 1)
    if status == "FAIL":
        return dict(result="VIOLATION", by="bfs", actions=json.loads(info))
    return dict(result="BOUNDED_SAFE", by="bfs", states=int(info))


def race(scope):
    from hybrid import schedule
    def command(engine):
        if engine == "bfs":
            return native("bfs", scope, scope[2])
        return [sys.executable, __file__, *map(str, scope[:3]), "--method", "or", "--k", "0"] + (
            ["--mutant"] if scope[3] else [])
    def accept(engine, out):
        r = bfs_answer(out) if engine == "bfs" else json.loads(out)
        return None if r["result"] == "UNKNOWN" else {k: r.get(k) for k in ("result", "by", "actions")}
    r = schedule(command, accept, "auto", .025, 60)
    return dict(result=r["result"], by=r["winner"], actions=r.get("actions"))


def solve(scope, method, k=0):
    if method == "bfs":
        return bfs_answer(subprocess.check_output(native("bfs", scope, scope[2]), text=True))
    if method == "race":
        return race(scope)
    visited = method.startswith("visited-")
    return handoff(scope, k, method.removeprefix("visited-"), visited)


def replay(scope, actions):
    """Runs the native Rust model on the witness."""
    return 0 < len(actions) <= scope[2] and subprocess.check_output(
        native("replay", scope, *actions), text=True).startswith("1 ")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("model", choices=["allocation", "queue", *EXTRACTED])
    p.add_argument("n", type=int)
    p.add_argument("depth", type=int)
    p.add_argument("--method", default="table",
                   choices=["bfs", "race", "or", "table", "box", "visited-or", "visited-table", "visited-box"])
    p.add_argument("--k", type=int, default=0)
    p.add_argument("--mutant", action="store_true")
    a = p.parse_args()
    if not 0 <= a.k < a.depth:
        p.error("need 0 <= k < depth")
    scope = (a.model, a.n, a.depth, a.mutant)
    r = solve(scope, a.method, a.k)
    if r["result"] == "VIOLATION" and not replay(scope, r["actions"]):
        sys.exit("witness failed native replay")
    print(json.dumps(r))
