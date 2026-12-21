"""Bounded safety driver. Python 3.10+, Linux, z3-solver 4.15.4.0."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BIN = ROOT / "target/adaptive/release/adaptive-demo"
TALLY = ROOT / "target/malachite/tally-smt/target/release/tally"
MODELS = ("ack", "allocation", "queue", "lock", "monitor", "malachite")


def build(checkout=None):
    subprocess.run(["cargo", "build", "--release", "--locked", "--target-dir",
                    ROOT / "target/adaptive"], cwd=HERE, check=True)
    if checkout:
        import runpy
        sys.path.insert(0, str(ROOT / "integration/malachite/tally_smt"))
        runpy.run_path(str(ROOT / "integration/malachite/tally_smt/run.py"))["build"](checkout)


def rust(scope, mode, *actions):
    name, n, depth, mutant = scope
    if name == "malachite":
        return [TALLY, "scale-mutant" if mutant else "scale", str(n), str(depth)]
    return [BIN, mode, name, str(n), str(depth), str(int(mutant)), *map(str, actions)]


def trace(scope, actions):
    out = subprocess.check_output(rust(scope, "trace", *actions), text=True)
    return [list(map(int, line.split())) for line in out.splitlines()]


class Region:
    """One symbolic data relation per explicitly enumerated control edge."""
    def __init__(self, scope):
        import z3
        self.z = z3
        self.s = z3.SolverFor("QF_BV")
        self.s.set(random_seed=0)
        self.edges = []
        self.actions = []
        self.states = []
        self.p = {k: z3.BitVec(k, 32) for k in "xyzXYZi"}
        self.p["bad"] = z3.BitVec("bad", 32)
        source = subprocess.check_output(rust(scope, "emit"), text=True)
        for block in source.split("EDGE ")[1:]:
            header, body = block.split("\n", 1)
            pre, op, post, size = map(int, header.split())
            [relation] = z3.parse_smt2_string(body, decls=self.p)
            assert z3.is_and(relation) and len(relation.children()) == 4
            self.edges.append((pre, op, post, size, relation))
        if not self.edges:
            raise ValueError("empty transition relation")
        self.phase, self.data = self.state(0)
        self.s.add(self.phase == 0, *(x == 0 for x in self.data))
        self.frontier = {0}

    def state(self, d):
        return (self.z.BitVec(f"phase{d}", 32),
                [self.z.BitVec(f"{k}{d}", 32) for k in "xyz"])

    def bad(self):
        z = self.z
        terms = {}
        for pre, _, _, _, relation in self.edges:
            if pre in self.frontier:
                # Last conjunct binds the property expression on pre-state data.
                expr = relation.arg(3).arg(1)
                terms[pre] = z.And(self.phase == pre, z.substitute(
                    expr, *((self.p[k], v) for k, v in zip("xyz", self.data))) != 0)
        if set(terms) != self.frontier:
            raise ValueError("missing property at a reachable phase")
        return z.Or(*terms.values())

    def extend(self):
        z = self.z
        d = len(self.actions)
        phase, data = self.state(d+1)
        a, i = z.BitVecs(f"action{d} payload{d}", 32)
        self.actions.append(a)
        pairs = [(self.p[k], v) for k, v in zip("xyzXYZi", [*self.data, *data, i])]
        edges, frontier = [], set()
        for pre, op, post, size, relation in self.edges:
            if pre not in self.frontier:
                continue
            frontier.add(post)
            step = z.And(*relation.children()[:3])
            edges.append(z.And(self.phase == pre, phase == post, z.ULT(i, size),
                               a == op*size+i, z.substitute(step, *pairs)))
        if not edges:
            raise ValueError("no enabled control edge")
        self.s.add(z.Or(*edges))
        self.phase, self.data, self.frontier = phase, data, frontier
        self.states.append([phase, *data])

    def check(self, scope, timeout_ms):
        z = self.z
        for d in range(scope[2]+1):
            if d:
                self.extend()
            bad = self.bad()
            self.s.set(timeout=timeout_ms)
            self.s.push()
            self.s.add(bad)
            result = self.s.check()
            if result == z.unknown:
                return "UNKNOWN " + self.s.reason_unknown()
            if result == z.sat:
                m = self.s.model()
                actions = [m.eval(a).as_long() for a in self.actions]
                return "FAIL " + json.dumps(actions)
            self.s.pop()
            self.s.add(z.Not(bad))
        return f"PASS {scope[2]}"


def symbolic(scope, ms):
    if scope[0] == "malachite":
        sys.path.insert(0, str(ROOT / "integration/malachite/tally_smt"))
        from scale_smt import check
        r = check(scope[1], scope[2], "incremental", ms, scope[3])
        if r["result"] == "SAT":
            return "FAIL " + json.dumps([ord(c)-48 for c in r["witness"]])
        return f"PASS {r['completed']}" if r["result"] == "UNSAT" else "UNKNOWN solver"
    return Region(scope).check(scope, ms)


def validate(scope, engine, text):
    status, payload = text.strip().split(" ", 1)
    if scope[0] == "malachite" and engine == "bfs":
        if status != "result=PASS" or scope[3]:
            return None
        return dict(result="BOUNDED_SAFE", states=int(payload.split()[0].split("=")[1]))
    if status == "PASS":
        if engine == "smt" and int(payload) != scope[2]:
            raise ValueError("partial scope")
        return dict(result="BOUNDED_SAFE", **({"states": int(payload)} if engine == "bfs" else {}))
    if status != "FAIL":
        return None
    actions = json.loads(payload)
    if not 0 < len(actions) <= scope[2]:
        raise ValueError("invalid trace length")
    if scope[0] == "malachite":
        if not scope[3]:
            raise ValueError("unexpected tally witness")
        subprocess.run([TALLY, "scale-replay", str(scope[1]), str(scope[2]),
                        "".join(chr(a+48) for a in actions)], check=True, stdout=subprocess.DEVNULL)
    else:
        rows = trace(scope, actions)
        if len(rows) != len(actions) or not rows[-1][-1]:
            raise ValueError("witness failed concrete replay")
    return dict(result="VIOLATION", actions=actions)


def run(scope, mode="auto", delay=.025, budget=30, solver_ms=8000):
    name, n, depth, mutant = scope
    if name not in MODELS or not 1 <= n <= 16 or not 1 <= depth <= 32:
        raise ValueError("unsupported scope")
    if name == "malachite" and (not 4 <= n <= 12 or depth > 24 or mutant):
        raise ValueError("use the original runner for tally fixtures")
    def command(engine):
        return (rust(scope, "bfs") if engine == "bfs" else
                [sys.executable, __file__, "_worker", json.dumps(scope), str(solver_ms)])
    return schedule(command, lambda engine, out: validate(scope, engine, out), mode, delay, budget)


def schedule(command, accept, mode, delay, budget):
    start = time.monotonic()
    running, errors, launched = {}, {}, []
    def launch(engine):
        cmd = command(engine)
        launched.append(engine)
        try:
            running[engine] = subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                                stderr=subprocess.PIPE, text=True)
        except OSError as exc:
            errors[engine] = str(exc)

    if mode not in ("auto", "bfs", "smt"):
        raise ValueError("unknown mode")
    launch("bfs" if mode == "auto" else mode)
    winner, outcome = None, dict(result="UNKNOWN")
    try:
        while time.monotonic()-start < budget:
            done = []
            for engine, proc in list(running.items()):
                if proc.poll() is None:
                    continue
                out, err = proc.communicate()
                del running[engine]
                if proc.returncode:
                    errors[engine] = err[-400:] or f"exit {proc.returncode}"
                    continue
                answer = accept(engine, out)
                if answer:
                    done.append((engine, answer))
                else:
                    errors[engine] = out.strip()
            if done:
                if len({r["result"] for _, r in done}) != 1:
                    raise RuntimeError("inconsistent verdicts")
                winner, outcome = done[0]
                break
            if mode == "auto" and "smt" not in launched and (
                    not running or time.monotonic()-start >= delay):
                launch("smt")
            if not running:
                break
            time.sleep(.0005)
    finally:
        for proc in running.values():
            if proc.poll() is None:
                proc.kill()
            proc.communicate()
    return dict(**outcome, winner=winner, launched=launched, errors=errors,
                seconds=time.monotonic()-start)


def main():
    if sys.argv[1:2] == ["_worker"]:
        print(symbolic(json.loads(sys.argv[2]), int(sys.argv[3])))
        return
    p = argparse.ArgumentParser()
    p.add_argument("model", choices=MODELS)
    p.add_argument("n", type=int)
    p.add_argument("depth", type=int)
    p.add_argument("--checkout", type=Path)
    p.add_argument("--mutant", action="store_true")
    p.add_argument("--mode", choices=["auto", "bfs", "smt"], default="auto")
    p.add_argument("--delay-ms", type=float, default=25)
    p.add_argument("--budget", type=float, default=30)
    args = p.parse_args()
    if args.model == "malachite" and not args.checkout:
        p.error("--checkout must point to the pinned Malachite tree")
    build(args.checkout)
    r = run((args.model, args.n, args.depth, args.mutant), args.mode,
            args.delay_ms/1000, args.budget)
    print(json.dumps(r))
    sys.exit({"BOUNDED_SAFE":0,"VIOLATION":1,"UNKNOWN":2}[r["result"]])


if __name__ == "__main__":
    main()
