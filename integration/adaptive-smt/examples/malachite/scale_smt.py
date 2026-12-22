"""Bounded bit-vector encoding for the scaling experiment.

Tally: seen-address mask + two counters. Oracle: independent pairwise history
of first arrivals + two counters. No proof assumptions are imported from Rust.
"""
import argparse
import json
import time

import z3


class ScaleTally:
    def __init__(self, n, wrong=False):
        self.n = n
        self.required = 2 * n // 3 + 1
        self.threshold = n // 3 + 1 if wrong else self.required
        self.ctx = z3.Context()
        self.solver = z3.SolverFor("QF_BV", ctx=self.ctx)
        self.solver.set(random_seed=0)
        self.width = n.bit_length()
        self.addr = []
        self.value = []
        self.mask = self.bv(0, n)
        self.count = [self.bv(0), self.bv(0)]
        self.oracle = [self.bv(0), self.bv(0)]
        self.outputs = [(self.count, self.oracle)]
        self.bad = []
        self.equal = []
        self.fresh_equal = []

    def bv(self, v, width=None):
        return z3.BitVecVal(v, self.width if width is None else width, self.ctx)

    def extend(self):
        """Append one transition to the SAME solver, without resetting."""
        t = len(self.addr)
        a = z3.BitVec(f"addr_{t}", self.width, self.ctx)
        v = z3.Bool(f"value2_{t}", self.ctx)
        self.solver.add(z3.ULT(a, self.bv(self.n)))
        bit = self.bv(1, self.n) << z3.ZeroExt(self.n - self.width, a)
        fresh = (self.mask & bit) == self.bv(0, self.n)
        # Independent predicate: no prior delivery came from this validator.
        first = z3.And(*(a != earlier for earlier in self.addr)) if t else z3.BoolVal(True, self.ctx)
        self.fresh_equal.append(fresh == first)
        self.addr.append(a)
        self.value.append(v)
        mask = z3.BitVec(f"mask_{t+1}", self.n, self.ctx)
        self.solver.add(mask == self.mask | bit)
        self.mask = mask
        count, oracle = [], []
        for i, wanted in enumerate((z3.Not(v), v)):
            c = z3.BitVec(f"count_{t+1}_{i}", self.width, self.ctx)
            o = z3.BitVec(f"oracle_{t+1}_{i}", self.width, self.ctx)
            self.solver.add(c == self.count[i] + z3.If(z3.And(fresh, wanted), self.bv(1), self.bv(0)))
            self.solver.add(o == self.oracle[i] + z3.If(z3.And(first, wanted), self.bv(1), self.bv(0)))
            count.append(c)
            oracle.append(o)
        self.count, self.oracle = count, oracle
        self.outputs.append((count, oracle))
        self.equal.append(z3.And(*(c == o for c, o in zip(count, oracle))))
        self.bad.append(z3.Or(*(z3.And(z3.UGE(c, self.bv(self.threshold)),
                                      z3.ULT(o, self.bv(self.required)))
                                for c, o in zip(count, oracle))))

    def constrain_action(self, t, a):
        self.solver.add(self.addr[t] == self.bv(a // 2),
                        self.value[t] == bool(a % 2))

    def output(self, model, d):
        count = [model.eval(x, model_completion=True).as_long() for x in self.outputs[d][0]]
        oracle = [model.eval(x, model_completion=True).as_long() for x in self.outputs[d][1]]
        assert count == oracle
        returned = -1 if d == 0 else count[int(z3.is_true(model.eval(self.value[d-1], model_completion=True)))]
        return (*count, sum(count), *(int(c >= self.threshold) for c in count), returned)

    def witness(self, model, depth):
        return "".join(chr(ord("0") + 2 * model.eval(a, model_completion=True).as_long() +
                           int(z3.is_true(model.eval(v, model_completion=True))))
                       for a, v in zip(self.addr[:depth], self.value[:depth]))


def check(n, depth, mode, timeout_ms, wrong=False):
    """Wall time covers construction and all queries; timeout covers entire case."""
    start = time.perf_counter()
    deadline = start + timeout_ms / 1000
    t = ScaleTally(n, wrong)
    setup_s = time.perf_counter() - start
    solve_s = 0.0
    queries = 0
    completed = 0
    stage = "unroll"

    def query(expr):
        nonlocal solve_s, queries
        remaining = int((deadline - time.perf_counter()) * 1000)
        if remaining <= 0:
            return "TIMEOUT", None
        t.solver.set(timeout=remaining)
        t.solver.push()
        t.solver.add(expr)
        now = time.perf_counter()
        verdict = t.solver.check()
        solve_s += time.perf_counter() - now
        queries += 1
        model = t.solver.model() if verdict == z3.sat else None
        reason = t.solver.reason_unknown() if verdict == z3.unknown else ""
        t.solver.pop()
        status = ("UNSAT" if verdict == z3.unsat else "SAT" if verdict == z3.sat
                  else "TIMEOUT" if reason in ("timeout", "canceled") else "UNKNOWN")
        return status, model

    witness = None
    result = "UNSAT"
    if mode == "cold":
        now = time.perf_counter()
        for _ in range(depth):
            t.extend()
        setup_s += time.perf_counter() - now
        stage = "all-prefixes"
        result, model = query(z3.Or(*t.bad))
        if result == "UNSAT":
            completed = depth
        elif result == "SAT":
            d = next(i + 1 for i, bad in enumerate(t.bad) if z3.is_true(model.eval(bad)))
            witness = t.witness(model, d)
    else:
        for d in range(1, depth + 1):
            now = time.perf_counter()
            if mode == "rebuild" and d > 1:
                # Same per-depth safety queries as incremental, but regenerate
                # all constraints in a fresh solver before each query.
                t = ScaleTally(n, wrong)
                for _ in range(d):
                    t.extend()
            else:
                t.extend()
            setup_s += time.perf_counter() - now
            if mode == "lemmas":
                # Prove a stronger relation at this bound BEFORE reusing it.
                # Prior checked equalities make the next query local. Never
                # add an unproved relation, even when a timeout occurs.
                stage = "fresh-and-count-equivalence"
                lemma = z3.And(t.fresh_equal[-1], t.equal[-1])
                result, model = query(z3.Not(lemma))
                if result != "UNSAT":
                    if result == "SAT":
                        raise AssertionError("tally/independent oracle equivalence violated")
                    break
                t.solver.add(lemma)
            stage = "prefix-safety"
            result, model = query(t.bad[-1])
            if result != "UNSAT":
                if result == "SAT":
                    witness = t.witness(model, d)
                break
            # A proved assertion can be retained to prune subsequent checks.
            t.solver.add(z3.Not(t.bad[-1]))
            completed = d
    if result == "SAT" and not wrong:
        raise AssertionError(f"unexpected property violation {witness!r}")
    if wrong and result == "UNSAT":
        raise AssertionError("too-small threshold was not detected")
    return dict(result=result, completed=completed, queries=queries, setup_s=setup_s,
                solve_s=solve_s, total_s=time.perf_counter()-start, stage=stage, witness=witness)


def compare(binary, n, depth):
    """Exact all-prefix comparison at tractable scopes for the new encoding."""
    import subprocess
    raw = subprocess.check_output([binary, "scale-prefixes", str(n), str(depth)], text=True)
    concrete = {}
    for row in raw.splitlines():
        prefix, *fields = row.split(",")
        assert prefix not in concrete
        concrete[prefix] = tuple(map(int, fields))
    expected = sum((2*n)**d for d in range(depth+1))
    assert len(concrete) == expected
    t = ScaleTally(n)
    # Build only the transition relation, no safety/equivalence lemmas.
    for _ in range(depth):
        t.extend()
    count = 0
    def visit(prefix):
        nonlocal count
        assert t.solver.check() == z3.sat
        assert t.output(t.solver.model(), len(prefix)) == concrete[prefix], prefix
        count += 1
        if len(prefix) < depth:
            for a in range(2*n):
                t.solver.push()
                t.constrain_action(len(prefix), a)
                visit(prefix + chr(ord("0") + a))
                t.solver.pop()
    visit("")
    assert count == expected
    return count


def main():
    p = argparse.ArgumentParser()
    p.add_argument("n", type=int)
    p.add_argument("depth", type=int)
    p.add_argument("mode", choices=["cold", "rebuild", "incremental", "lemmas"])
    p.add_argument("--timeout-ms", type=int, default=10000)
    p.add_argument("--wrong", action="store_true")
    args = p.parse_args()
    if not 4 <= args.n <= 12 or not 1 <= args.depth <= 24:
        p.error("scope must be 4..12 validators, 1..24 deliveries")
    print(json.dumps(check(args.n, args.depth, args.mode, args.timeout_ms, args.wrong)))


if __name__ == "__main__":
    main()
