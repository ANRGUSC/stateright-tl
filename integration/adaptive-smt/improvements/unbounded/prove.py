"""Unbounded proof attempts for one System.

    python prove.py <kind|simple|houdini|spacer> <model> <N or largest input> [--mutant]

PROVED      no reachable state violates the property, at any depth, for this N or domain
REFUTED     a concrete action sequence, to be replayed natively
UNKNOWN     anything else (k exhausted, timeout, solver gave up). Never means safe.
"""
import argparse
import itertools
import json
import time
from typing import NamedTuple

import z3

from systems import FULL, System, lit, popcount, wide


class Candidate(NamedTuple):
    text: str
    expr: z3.BoolRef
    split: bool = False     # prove its step by enumerating System.split


class Budget(Exception):
    pass


class Prover:
    def __init__(self, system, seconds=50):
        self.y = system
        self.deadline = time.monotonic() + seconds

    def check(self, solver, *assumptions):
        left = int((self.deadline - time.monotonic()) * 1000)
        if left <= 0:
            raise Budget("time limit")
        solver.set(timeout=left)
        r = solver.check(*assumptions)
        if r == z3.unknown:
            raise Budget(solver.reason_unknown())
        return r == z3.sat

    def at(self, e, j):
        y = self.y
        old = [*y.vars, *y.inputs]
        return z3.substitute(e, *((v, z3.Const(f"{v}@{j}", v.sort())) for v in old))

    def step(self, j):
        """T(s_j, i_j, s_j+1)."""
        y = self.y
        return z3.And(self.at(y.legal, j), *(self.at(v, j + 1) == self.at(e, j)
                                           for v, e in zip(y.vars, y.next)))

    def concrete(self, model, k):
        def value(v, j):
            x = model.eval(self.at(v, j), model_completion=True)
            return int(z3.is_true(x)) if z3.is_bool(v) else x.as_long()
        inputs = [[value(v, j) for v in self.y.inputs] for j in range(k + 1)]
        states = [[value(v, j) for v in self.y.vars] for j in range(k + 1)]
        return inputs, states

    def reach(self, goal, kmax):
        """Shortest execution whose last state (and input) satisfies goal."""
        s = z3.SolverFor("QF_BV")
        s.add(self.at(self.y.init, 0))
        for k in range(kmax + 1):
            s.push()
            s.add(self.at(goal, k))
            if self.check(s):
                return self.concrete(s.model(), k)
            s.pop()
            s.add(self.step(k))
        return None

    def induct(self, simple=False, inv=(), kmax=40):
        """k-induction: k steps from ANY state (satisfying proved `inv`) that pass
        the property cannot end in a violation, and no violation within the first
        k states from init. k=0 means the property holds in every state."""
        y = self.y
        base, step = z3.SolverFor("QF_BV"), z3.SolverFor("QF_BV")
        base.add(self.at(y.init, 0))
        for k in range(kmax + 1):
            for e in inv:
                step.add(self.at(e, k))
            if simple:
                step.add(*(z3.Or(*(self.at(v, j) != self.at(v, k) for v in y.vars)) for j in range(k)))
            # A fresh solver simplifies far better than an incremental one at k=0.
            query = step if k else z3.SolverFor("QF_BV")
            query.push()
            query.add(self.at(z3.And(y.fail, *inv), k))
            if not self.check(query):   # the base was checked for depths 0..k-1 below
                return "PROVED", k
            query.pop()
            base.push()
            base.add(self.at(y.fail, k))
            if self.check(base):
                return "REFUTED", self.concrete(base.model(), k)
            base.pop()
            for s in (base, step):
                s.add(z3.Not(self.at(y.fail, k)), self.step(k))
        return "UNKNOWN", f"not {kmax}-inductive"

    def broken_by(self, inv, target, split):
        """Find a step from a state in `inv` that passes the property but whose
        successor falsifies target. Returns a test for the successor, or None."""
        y = self.y
        to = list(zip(y.vars, y.next))
        # A popcount step is hard while the voter is symbolic and trivial once it
        # is fixed. So enumerate that finite input and keep the state symbolic.
        for case in (y.split if split else [[]]):
            def after(e):
                return z3.simplify(z3.substitute(z3.substitute(e, *to), *case))
            s = z3.SolverFor("QF_BV")
            s.add(*inv, z3.Not(after(target)),
                  *(z3.simplify(z3.substitute(e, *case)) for e in (y.legal, z3.Not(y.fail))))
            if self.check(s):
                m = s.model()
                return lambda e: z3.is_true(m.eval(after(e), model_completion=True))
        return None

    def houdini(self, live):
        """Largest subset of the candidates that holds initially and is preserved
        by every step that passes the property. Everything else is dropped."""
        init = z3.SolverFor("QF_BV")
        init.add(self.y.init)
        live = [c for c in live if not self.check(init, z3.Not(c.expr))]
        while True:
            start = len(live)
            while batch := [c.expr for c in live if not c.split]:
                holds = self.broken_by([c.expr for c in live], z3.And(*batch), False)
                if holds is None:
                    break
                live = [c for c in live if holds(c.expr)]
            for c in [c for c in live if c.split]:
                holds = c in live and self.broken_by([c.expr for c in live], c.expr, True)
                if holds:
                    live = [c for c in live if holds(c.expr)]
            if len(live) == start:      # one full pass without a counterexample
                return live

    def certify(self, inv, k, simple=False):
        """Recheck a finished proof from scratch in fresh solvers."""
        s = z3.Solver()
        exprs = [c.expr for c in inv]
        s.add(self.y.init, z3.Not(z3.And(*exprs)))
        batch = z3.And(*(c.expr for c in inv if not c.split))
        return (not self.check(s) and self.broken_by(exprs, batch, False) is None
                and all(self.broken_by(exprs, c.expr, True) is None for c in inv if c.split)
                and self.induct(simple, exprs, kmax=k)[0] == "PROVED")

    def core(self, inv, claim, case=()):
        """The members of inv that Z3 used to prove claim."""
        s = z3.SolverFor("QF_BV")
        on = [z3.Bool(f"on{j}") for j in range(len(inv))]
        s.add(*(z3.Implies(p, c.expr) for p, c in zip(on, inv)),
              z3.simplify(z3.substitute(z3.Not(claim), *case)))
        assert not self.check(s, *on)
        used = {str(p) for p in s.unsat_core()}
        return [c for p, c in zip(on, inv) if str(p) in used]

    def minimize(self, inv, k):
        """A smaller invariant, only so that the printed one is readable: close the
        facts used against `fail` under the facts used to preserve them, then
        delete greedily if few are left. The caller certifies the result."""
        y = self.y
        keep = inv
        if k == 0:
            keep, todo = {}, self.core(inv, z3.Not(y.fail))
            while todo:
                c = todo.pop()
                if c.text not in keep:
                    keep[c.text] = c
                    post = z3.substitute(c.expr, *zip(y.vars, y.next))
                    claim = z3.Implies(z3.And(y.legal, z3.Not(y.fail)), post)
                    for case in (y.split if c.split else [[]]):
                        todo += self.core(inv, claim, case)
            keep = list(keep.values())
        before = None
        while len(keep) <= 12 and before != len(keep):
            before = len(keep)
            for c in sorted(keep, key=lambda c: -len(c.text)):
                rest = [d for d in keep if d is not c]
                if self.certify(rest, k):
                    keep = rest
        return keep


def candidates(y):
    """Template instances consistent with sampled native states (a filter only)."""
    rows = [r[1] for r in y.samples()]
    out = {}

    def add(text, expr, keep, group, guard):
        if all(keep(*r) for r in group):
            if guard is not None:
                text, expr = f"{y.vars[y.ctl]}=={guard} -> {text}", z3.Implies(y.vars[y.ctl] == guard, expr)
            out.setdefault(text, Candidate(text, expr, "popcount" in text))

    for text, expr in y.init_atoms:
        out[text] = Candidate(text, expr)
    data = [j for j in range(len(y.vars)) if j != y.ctl]
    for guard in ([None, *y.phases] if len(y.phases) > 1 else [None]):
        group = [r for r in rows if guard is None or r[y.ctl] == guard]
        if not group:
            continue
        for j in data:
            v = y.vars[j]
            vals = [r[j] for r in group]
            lo, hi = min(vals), max(vals)
            if lo == hi:
                add(f"{v} == {lo}", v == lit(v, lo), lambda *_: True, group, guard)
            if z3.is_bool(v) or lo == hi:
                continue
            for text, c, op in ((f"{v} >= {lo}", lo, z3.UGE), (f"{v} <= {hi}", hi, z3.ULE),
                                (f"{v} <= {2**hi.bit_length()-1}", 2**hi.bit_length() - 1, z3.ULE)):
                if 0 < c < 2**v.size() - 1:
                    add(text, op(v, c), lambda *_: True, group, guard)
        vecs = [j for j in data if not z3.is_bool(y.vars[j])]
        for j, k in itertools.permutations(vecs, 2):
            v, w = y.vars[j], y.vars[k]
            if v.sort() == w.sort():
                n = v.size()
                if j < k:
                    add(f"{v} == {w}", v == w, lambda *r: r[j] == r[k], group, guard)
                    add(f"{v}&{w} == 0", v & w == 0, lambda *r: r[j] & r[k] == 0, group, guard)
                add(f"{v}&~{w} == 0", v & ~w == 0, lambda *r: r[j] & ~r[k] == 0, group, guard)
                add(f"{v} >= {w}", z3.UGE(v, w), lambda *r: r[j] >= r[k], group, guard)
                add(f"{v} >= 2*{w}", z3.UGE(wide(v), 2 * wide(w)), lambda *r: r[j] >= 2 * r[k], group, guard)
                for h in vecs:
                    if j < k and h not in (j, k) and y.vars[h].sort() == v.sort():
                        add(f"{v}|{w} == {y.vars[h]}", v | w == y.vars[h],
                            lambda *r: r[j] | r[k] == r[h], group, guard)
            elif v.size() > w.size():
                add(f"popcount({v}) == {w}", popcount(v, w.size()) == w,
                    lambda *r: r[j].bit_count() == r[k], group, guard)
        if y.ctl is not None:     # packed words from engine/main.rs
            # Register correspondence: bits that agree in every sampled state.
            classes = {}
            for j in vecs:
                for i in range(y.vars[j].size()):
                    column = 0
                    for r in group:
                        column = column << 1 | (r[j] >> i & 1)
                    if column and column != (1 << len(group)) - 1:
                        classes.setdefault(column, []).append((j, i))
            for bits in classes.values():
                for (j, i), (k, h) in zip(bits, bits[1:]):
                    v, w = y.vars[j], y.vars[k]
                    add(f"{v}[{i}] == {w}[{h}]", z3.Extract(i, i, v) == z3.Extract(h, h, w),
                        lambda *_: True, group, guard)
    return list(out.values())


def spacer(y, seconds):
    fp = z3.Fixedpoint()
    fp.set(engine="spacer", timeout=int(seconds * 1000))
    inv = z3.Function("Inv", *(v.sort() for v in y.vars), z3.BoolSort())
    err = z3.Function("Err", z3.BoolSort())
    fp.register_relation(inv, err)
    fp.declare_var(*y.vars, *y.inputs)
    fp.rule(inv(*y.vars), y.init)
    fp.rule(inv(*y.next), [inv(*y.vars), y.legal, z3.Not(y.fail)])
    fp.rule(err(), [inv(*y.vars), y.fail])
    try:
        r = fp.query(err())
    except z3.Z3Exception as e:
        return "UNKNOWN", str(e)
    if r == z3.sat:
        return "REFUTED", None
    if r == z3.unknown:
        return "UNKNOWN", fp.reason_unknown()
    return "PROVED", fp


def spacer_invariant(y, fp):
    inv = z3.Function("Inv", *(v.sort() for v in y.vars), z3.BoolSort())
    return z3.substitute_vars(fp.get_cover_delta(-1, inv(*y.vars).decl()), *y.vars)


def prove(y, method, seconds=50, kmax=40):
    """dict(verdict, k, invariants, witness, detail)."""
    p = Prover(y, seconds)
    inv, result = [], None
    try:
        if method in ("kind", "simple"):
            result = p.induct(method == "simple", kmax=kmax)
        elif method == "spacer":
            result = spacer(y, seconds)
            if result[0] == "PROVED":
                return dict(verdict="PROVED", k=None, invariants=None, fixedpoint=result[1])
            if result[0] == "REFUTED":
                return dict(verdict="REFUTED", witness=None)
        else:
            result = p.induct(kmax=1)
            if result[0] == "UNKNOWN":
                inv = p.houdini(candidates(y))
                result = p.induct(inv=[c.expr for c in inv], kmax=2)
    except Budget as e:
        result = "UNKNOWN", str(e)
    verdict, info = result
    if verdict == "PROVED":
        return dict(verdict=verdict, k=info, invariants=inv)
    if verdict == "REFUTED":
        return dict(verdict=verdict, witness=info)
    return dict(verdict=verdict, detail=info)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("method", choices=["kind", "simple", "houdini", "spacer"])
    p.add_argument("model")
    p.add_argument("param", type=lambda s: FULL if s == "full" else int(s))
    p.add_argument("--mutant", action="store_true")
    p.add_argument("--seconds", type=float, default=50)
    p.add_argument("--certify", action="store_true", help="recheck a proof in fresh solvers")
    a = p.parse_args()
    y = System(a.model, a.param, a.mutant)
    r = prove(y, a.method, a.seconds)
    note = ""
    if r["verdict"] == "PROVED":
        note = f" k={r['k']} invariants={len(r['invariants'] or [])}"
        if a.certify:
            inv, k = r["invariants"], r["k"]
            if a.method == "spacer":
                inv, k = [Candidate("(solver-generated)", spacer_invariant(y, r["fixedpoint"]))], 0
            note += f" certified={Prover(y, 60).certify(inv, k, a.method == 'simple')}"
    elif r["verdict"] == "REFUTED" and r["witness"]:
        note = " " + json.dumps(r["witness"][0])
    elif r["verdict"] == "UNKNOWN":
        note = " " + r["detail"]
    print(r["verdict"] + note, flush=True)


if __name__ == "__main__":
    main()
