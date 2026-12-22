"""Handwritten bounded SMT transition model of VoteCount::add, not a Rust translator."""
import itertools
import subprocess
import sys
import time

import z3

N, DEPTH, VALUES = 4, 4, (1, 2)
REQUIRED = 3  # independent specification, strict >2/3 of 4


class Tally:
    def __init__(self, wrong=False):
        self.ctx = z3.Context()
        ctx = self.ctx
        self.solver = z3.Solver(ctx=ctx)
        self.solver.set(random_seed=0)
        self.actions = [z3.Int(f"action_{t}", ctx) for t in range(DEPTH)]
        self.address = [a / 2 for a in self.actions]
        self.value = [a % 2 + 1 for a in self.actions]
        self.seen = [[z3.Bool(f"seen_{t}_{v}", ctx) for v in range(N)]
                     for t in range(DEPTH + 1)]
        self.count = [[z3.Int(f"count_{t}_{v}", ctx) for v in VALUES]
                      for t in range(DEPTH + 1)]
        self.solver.add(*(z3.Not(s) for s in self.seen[0]),
                        *(c == 0 for c in self.count[0]))
        for t, a in enumerate(self.actions):
            self.solver.add(a >= 0, a < N * len(VALUES))
            new = z3.Or(*(z3.And(self.address[t] == v, z3.Not(self.seen[t][v]))
                          for v in range(N)))
            for v in range(N):
                self.solver.add(self.seen[t + 1][v] == z3.Or(
                    self.seen[t][v], self.address[t] == v))
            for i, value in enumerate(VALUES):
                self.solver.add(self.count[t + 1][i] == self.count[t][i] +
                                z3.If(z3.And(new, self.value[t] == value), 1, 0))
        # Real threshold uses exact strict cross multiplication. Wrong fixture uses >1/3.
        self.quorum = [[3 * c > (1 if wrong else 2) * N for c in row]
                       for row in self.count]
        # Independent history oracle: count first occurrences of an address
        # with a given value directly, without consulting seen or count.
        self.bad = []
        for d in range(1, DEPTH + 1):
            for i, value in enumerate(VALUES):
                independent = z3.Sum([
                    z3.If(z3.And(self.value[t] == value,
                                 *(self.address[t] != self.address[k] for k in range(t))), 1, 0)
                    for t in range(d)])
                self.bad.append(z3.And(self.quorum[d][i], independent < REQUIRED))

    def output(self, model, depth):
        def integer(expr):
            return model.eval(expr, model_completion=True).as_long()
        def boolean(expr):
            return int(z3.is_true(model.eval(expr, model_completion=True)))
        counts = [integer(c) for c in self.count[depth]]
        returned = -1 if depth == 0 else integer(z3.If(
            self.value[depth - 1] == VALUES[0], *self.count[depth]))
        return (*counts, integer(z3.Sum(self.count[depth])),
                *(boolean(q) for q in self.quorum[depth]), returned)


def check(wrong):
    start = time.perf_counter()
    tally = Tally(wrong)
    tally.solver.add(z3.Or(*tally.bad))
    setup = time.perf_counter()
    verdict = tally.solver.check()
    end = time.perf_counter()
    if wrong:
        assert verdict == z3.sat, verdict
        model = tally.solver.model()
        depth = next(d for d in range(1, DEPTH + 1)
                     if any(z3.is_true(model.eval(b)) for b in tally.bad[(d-1)*2:d*2]))
        print("".join(str(model.eval(a).as_long()) for a in tally.actions[:depth]))
    else:
        assert verdict == z3.unsat, verdict
        print(f"result=UNSAT z3={z3.get_version_string()} setup_s={setup-start:.9f} "
              f"solve_s={end-setup:.9f} total_s={end-start:.9f}")


def compare(binary):
    start = time.perf_counter()
    raw = subprocess.check_output([binary, "prefixes"], text=True)
    concrete = {}
    for line in raw.splitlines():
        prefix, *outputs = line.split(",")
        assert prefix not in concrete
        concrete[prefix] = tuple(map(int, outputs))
    # Independently check complete prefix coverage (including the empty history).
    expected = {"".join(p) for d in range(DEPTH + 1)
                for p in itertools.product("01234567", repeat=d)}
    assert concrete.keys() == expected
    tally = Tally()
    matched = 0

    def visit(prefix):
        nonlocal matched
        assert tally.solver.check() == z3.sat, prefix
        actual = tally.output(tally.solver.model(), len(prefix))
        assert actual == concrete[prefix], (prefix, actual, concrete[prefix])
        matched += 1
        if len(prefix) < DEPTH:
            for a in range(8):
                tally.solver.push()
                tally.solver.add(tally.actions[len(prefix)] == a)
                visit(prefix + str(a))
                tally.solver.pop()

    visit("")
    assert matched == len(expected) == 4681
    print(f"Differential: {matched} prefixes, all six output fields matched; "
          f"wall={time.perf_counter()-start:.3f}s (not included in benchmark)")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "compare":
        compare(sys.argv[2])
    elif mode in ("check", "mutant"):
        check(mode == "mutant")
    else:
        raise SystemExit("unknown mode")
