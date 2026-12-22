"""Run pinned source slices through native Stateright and AST-extracted Z3."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from lower import PINS, fetch, methods, text, Lower

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "engine"))
from hybrid import ROOT, schedule

TARGET = ROOT / "target/adaptive"
SOURCE = TARGET / "upstream"
BIN = TARGET / "release/native-slices"


def build():
    fetch(SOURCE)
    bodies = SOURCE / "methods.rs"
    with bodies.open("w") as out:
        for name, pin in PINS.items():
            print("impl", pin[4], "{", file=out)
            for fn in methods(SOURCE, name).values():
                print(text(fn), file=out)
            print("}", file=out)
    subprocess.run(["cargo", "build", "--release", "--locked", "--features", "extracted",
                    "--bin", "native-slices", "--target-dir", TARGET], cwd=HERE.parent,
                   env=dict(os.environ, EXTRACTED_METHODS=str(bodies)), check=True)


def native(scope, mode, *actions):
    name, size, depth, mutant = scope
    return [BIN, mode, name, str(size), str(depth), str(int(mutant)), *map(str, actions)]


class Extracted:
    def __init__(self, scope):
        import z3 as z
        self.z = z
        self.name, self.size, self.depth, self.mutant = scope
        self.functions = methods(SOURCE, self.name)
        self.s = z.SolverFor("QF_BV")
        self.actions = []
        fields = (dict(matched=3, next_idx=5, paused=True) if self.name == "raft" else
                  dict(cwnd=2048, mss=1024, ssthresh=2**64-1, rwnd=65536,
                       in_fast_recovery=False, in_rto_recovery=False))
        self.state = {k: z.BoolVal(v) if type(v) is bool else z.BitVecVal(v, 64)
                      for k, v in fields.items()}
        self.bad = z.BoolVal(False)
        self.defined = z.BoolVal(True)

    def extend(self):
        z, old = self.z, self.state
        a = z.BitVec(f"action{len(self.actions)}", 64)
        self.actions.append(a)
        self.s.add(z.ULT(a, self.size))
        if self.name == "raft":
            lower = Lower(self.functions, old)
            advanced = lower.call("maybe_update", a)
            self.defined = z.And(*lower.guards)
            new = lower.state
            if self.mutant:
                new["paused"] = z.Or(advanced, new["paused"])
            # Postconditions from the adapter, never assumed on the transition.
            self.bad = z.Or(new["matched"] != z.If(z.UGT(a, old["matched"]), a, old["matched"]),
                            new["next_idx"] != z.If(z.UGT(a+1, old["next_idx"]), a+1, old["next_idx"]),
                            advanced != (new["matched"] != old["matched"]),
                            new["paused"] != z.And(old["paused"], z.Not(advanced)))
        else:
            timeout = (a & 1) == 1
            flight = z.LShR(a, 1)*1024
            loss, rto = (Lower(self.functions, old) for _ in range(2))
            loss.call("on_loss", None, flight)
            rto.call("on_rto", None, flight)
            self.defined = z.If(timeout, z.And(*rto.guards), z.And(*loss.guards))
            new = {k: z.If(timeout, rto.state[k], loss.state[k]) for k in old}
            if self.mutant:
                new["ssthresh"] = z.If(z.And(timeout, old["in_rto_recovery"]), 0, new["ssthresh"])
            self.bad = z.Or(
                z.ULT(new["ssthresh"], 2*new["mss"]), z.ULT(new["cwnd"], new["mss"]),
                z.If(timeout, z.Or(new["cwnd"] != new["mss"], z.Not(new["in_rto_recovery"]),
                                   new["in_fast_recovery"],
                                   z.And(old["in_rto_recovery"], new["ssthresh"] != old["ssthresh"])),
                     z.Or(z.Not(new["in_fast_recovery"]),
                          z.And(old["in_fast_recovery"], z.Or(*(new[k] != old[k] for k in old))))))
        self.state = {k: z.simplify(v) for k, v in new.items()}

    def check(self, timeout_ms):
        z = self.z
        self.s.set(timeout=timeout_ms)
        for _ in range(self.depth):
            self.extend()
            self.s.push()
            self.s.add(z.Or(self.bad, z.Not(self.defined)))
            status = self.s.check()
            if status == z.unknown:
                return "UNKNOWN " + self.s.reason_unknown()
            if status == z.sat:
                model = self.s.model()
                if not z.is_true(model.eval(self.defined, model_completion=True)):
                    return "UNKNOWN arithmetic guard"
                return "FAIL " + json.dumps([model.eval(a, model_completion=True).as_long()
                                             for a in self.actions])
            self.s.pop()
            self.s.add(self.defined, z.Not(self.bad))
        return f"PASS {self.depth}"


def run(scope, mode="auto", delay=.025, budget=30):
    name, size, depth, mutant = scope
    if name not in PINS or not 1 <= size <= 4096 or not 1 <= depth <= 16:
        raise ValueError("unsupported scope")

    def command(engine):
        if engine == "bfs":
            return native(scope, "bfs")
        return [sys.executable, __file__, "_worker", json.dumps(scope)]

    def accept(engine, output):
        status, value = output.strip().split(" ", 1)
        if status == "PASS":
            if engine == "smt" and int(value) != depth:
                raise ValueError("partial SMT result")
            return dict(result="BOUNDED_SAFE", states=int(value) if engine == "bfs" else None)
        if status == "FAIL":
            actions = json.loads(value)
            if not 1 <= len(actions) <= depth:
                raise ValueError("invalid witness length")
            subprocess.run(native(scope, "replay", *actions), check=True, stdout=subprocess.DEVNULL)
            return dict(result="VIOLATION", actions=actions)
        return None
    return schedule(command, accept, mode, delay, budget)


if __name__ == "__main__":
    if sys.argv[1:2] == ["_worker"]:
        print(Extracted(json.loads(sys.argv[2])).check(8000))
        sys.exit()
    p = argparse.ArgumentParser()
    p.add_argument("model", choices=PINS)
    p.add_argument("size", type=int)
    p.add_argument("depth", type=int)
    p.add_argument("--mode", choices=["bfs", "auto", "smt"], default="auto")
    p.add_argument("--mutant", action="store_true")
    args = p.parse_args()
    build()
    result = run((args.model, args.size, args.depth, args.mutant), args.mode)
    print(json.dumps(result))
    sys.exit({"BOUNDED_SAFE": 0, "VIOLATION": 1, "UNKNOWN": 2}[result["result"]])
