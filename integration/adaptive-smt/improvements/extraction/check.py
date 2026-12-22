"""Z3 checks of the closed systems. One line on stdout.

    check.py bmc raft 32 6 [--mutant]   every event sequence of length <= 6, inputs < 32
    check.py kind raft 32 3             k-induction on the property alone, k = 1..3
    check.py inv raft 32 1              the same with the harness strengthening added
    check.py valid threshold quorum     a pure function returns true for all u64 inputs

PASS bounded, PASS unbounded, FAIL trace (not yet replayed), or UNKNOWN reason.
"""
import sys

import z3

from components import SPECS, system
from lowering import bits

TIMEOUT_MS = 30000


class Transition:
    def __init__(self, name, inputs, mutant=False, strengthen=False):
        if not 0 < inputs < 1 << 64:
            raise ValueError("inputs must be a nonzero u64")
        self.events = SPECS[name][4]
        self.c = system(name, mutant)
        self.inputs, self.strengthen = inputs, strengthen
        self.types = self.c.scalars()
        self.s, self.domain = self.c.fresh("s")
        self.a = [z3.BitVec("kind", 8), z3.BitVec("x", 64), z3.BitVec("y", 64)]
        self.new, self.enabled, self.guard = self.c.call("step", self.s, self.a)
        self.goal = self.holds(self.s)
        self.init = self.c.call("init", None)[1]
        kind, x, y = self.a
        self.legal = z3.And(z3.ULT(kind, len(self.events)), z3.ULT(x, inputs), z3.ULT(y, inputs), *(
            z3.Implies(kind == i, z3.And(z3.BoolVal(n > 0) if n else x == 0, z3.BoolVal(True) if n > 1 else y == 0))
            for i, (_, n) in enumerate(self.events)))
        # A panic is a violation even if the step would have been disabled later on.
        self.bad = z3.Or(z3.Not(self.guard), z3.And(self.enabled, z3.Not(self.at(self.goal, self.new))))

    def holds(self, s):
        _, safe, defined = self.c.call("safe", s)
        if self.strengthen:
            _, inv, d = self.c.call("inv", s, [self.inputs])
            return z3.And(safe, defined, inv, d)
        return z3.And(safe, defined)

    def at(self, f, s, a=None):
        pairs = [(self.s[k], s[k]) for k in self.s] + list(zip(self.a, a or self.a))
        return z3.substitute(f, *pairs)

    def frame(self, i):
        return ({k: z3.Const(f"{k}@{i}", v.sort()) for k, v in self.s.items()},
                [z3.BitVec(f"{n}@{i}", v.size()) for n, v in zip("kxy", self.a)])

    def link(self, solver, s, a, t):
        """Assert that a leads from s to t. Only called once the panic check has passed."""
        solver.add(self.at(self.enabled, s, a), self.at(self.guard, s, a),
                   *(t[k] == self.at(self.new[k], s, a) for k in t))


def bmc(t, depth):
    solver = z3.SolverFor("QF_BV")
    solver.set(timeout=TIMEOUT_MS)
    s, a = t.frame(0)
    solver.add(*(s[k] == t.init[k] for k in s))
    actions = []

    def refuted(bad):
        solver.push()
        solver.add(bad)
        r = solver.check()
        if r == z3.sat:
            m = solver.model()
            return "FAIL " + " ".join(",".join(str(m.eval(v, model_completion=True)) for v in b) for b in actions)
        if r == z3.unknown:
            return "UNKNOWN " + solver.reason_unknown()
        solver.pop()

    if out := refuted(z3.Not(t.at(t.goal, s))):
        return out
    for i in range(depth):
        solver.add(t.at(t.legal, s, a))
        actions.append(a)
        if out := refuted(t.at(t.bad, s, a)):
            return out
        u, b = t.frame(i+1)
        t.link(solver, s, a, u)
        solver.add(t.at(t.goal, u))  # proved by the query above
        s, a = u, b
    return f"PASS bounded depth={depth}"


def induction(t, k):
    """Base cases of length < k from init, then: k good states in a row have only good successors."""
    base = bmc(t, k-1)
    if not base.startswith("PASS"):
        return "UNKNOWN strengthening fails in a base case" if t.strengthen else base
    solver = z3.SolverFor("QF_BV")
    solver.set(timeout=TIMEOUT_MS)
    s, a = t.frame(0)
    solver.add(*(t.at(t.domain, s), t.at(t.goal, s), t.at(t.legal, s, a)))
    for i in range(1, k):
        u, b = t.frame(i)
        t.link(solver, s, a, u)
        solver.add(t.at(t.goal, u), t.at(t.legal, u, b))
        s, a = u, b
    solver.add(t.at(t.bad, s, a))
    r = solver.check()
    if r == z3.unsat:
        return f"PASS unbounded k={k}"
    return f"UNKNOWN not {k}-inductive" if r == z3.sat else "UNKNOWN " + solver.reason_unknown()


def valid(name, method):
    c = system(name)
    args = [z3.BitVec(n, bits(ty)) for n, ty in c.params(method)]
    _, ok, guard = c.call(method, None, args)
    solver = z3.SolverFor("QF_BV")
    solver.set(timeout=TIMEOUT_MS)
    solver.add(z3.Not(z3.And(ok, guard)))
    r = solver.check()
    return "PASS all inputs" if r == z3.unsat else f"FAIL {solver.model()}" if r == z3.sat else "UNKNOWN " + solver.reason_unknown()


def main(mode, name, *rest):
    mutant = "--mutant" in rest
    if mode == "valid":
        return valid(name, rest[0])
    inputs, depth = map(int, rest[:2])
    if mode == "bmc":
        return bmc(Transition(name, inputs, mutant), depth)
    t = Transition(name, inputs, mutant, strengthen=mode == "inv")
    for k in range(1, depth+1):
        out = induction(t, k)
        if "inductive" not in out:
            break
    return out


if __name__ == "__main__":
    print(main(*sys.argv[1:]))
