"""Checks run before every benchmark. `python checks.py [--quick]`"""
import builtins
import random
import sys
import time

import z3

import compose
import contract
import lia
from model import MUTANTS, build, components, native
import smt

QUICK = "--quick" in sys.argv


def constants(terms, row):
    return [(t, z3.BoolVal(v == 1) if z3.is_bool(t) else z3.IntVal(v) if z3.is_int(t) else z3.BitVecVal(v, t.size()))
            for t, v in zip(terms, row, strict=True)]


def differential(f, bound, bv, mutant="none", every=1):
    """Compare one symbolic step with the native step for every event in every reachable state."""
    c = smt.Cluster(f, mutant, bv)
    after = {k: z3.Const(k + "'", v.sort()) for k, v in c.s.items()}
    results = {"V": c.violated, "D": z3.Not(z3.Or(c.violated, c.enabled)),
               "": z3.And(c.enabled, z3.Not(c.violated), *(c.new[k] == v for k, v in after.items()))}
    wrong = total = 0
    for line in native("none", "edges", f, bound).splitlines()[::every]:
        if line:
            state, event, result = line.split(";")
            pairs = constants([*c.s.values(), *c.a], map(int, (state + " " + event).split()))
            pairs += [] if result in "VD" else constants(after.values(), map(int, result.split()))
            wrong += not z3.is_true(z3.simplify(z3.substitute(results[result if result in "VD" else ""], *pairs)))
            total += 1
    return wrong, total


def methods(count):
    """Compare every lowered method with the native one on 64-bit values biased to boundaries, both
    as bit vectors and translated to integers. States need not be reachable."""
    rng, jobs = random.Random(1), []
    near = [0, 1, 2, 3, 2**32, 2**63, 2**64-2, 2**64-1]
    for c, names in zip(components(), (("init", "step", "safe", "inv", "in_snapshot"),
                                       ("init", "append", "maybe_commit", "quorum", "unblocked"))):
        for name in names:
            state = {} if name == "init" else c.fresh("s")[0]
            args = [z3.BitVec(n, 8 if ty == "u8" else 64) for n, ty in c.params(name)]
            new, ret, guard = c.call(name, state or None, args)
            ret = list(ret.values()) if isinstance(ret, dict) else [] if ret is None else [ret]
            terms = [guard, *new.values(), *ret]
            for _ in range(count):
                base = rng.choice(near) if rng.random() < .3 else rng.getrandbits(64)

                def draw(v, key):
                    if z3.is_bool(v):
                        return rng.getrandbits(1)
                    if v.size() == 8:
                        return rng.randrange(3 if "state" in key else 9) or 1
                    if key.startswith("s.p.ins"):
                        return rng.randrange(4)
                    return (base + rng.randrange(-2, 3)) % 2**64 if rng.random() < .7 else rng.choice(near)
                row = [draw(v, k) for v, k in zip([*state.values(), *args], [*(f"s.{k}" for k in state), *(str(a) for a in args)])]
                jobs.append((f"{c.name}::{name}", [*state.values(), *args], row, terms))
    lines = "\n".join(" ".join([name, *map(str, row)]) for name, _, row, _ in jobs)
    out = native("none", "calls", input=lines).splitlines()
    panics = 0
    for (name, before, row, terms), line in zip(jobs, out, strict=True):
        want = line.split()
        panics += want[0] == "panic"
        for form in (lambda t: t, lia.translate):
            got = [z3.simplify(z3.substitute(form(t), *constants([form(b) for b in before], row))) for t in terms]
            assert z3.is_true(got[0]) == (want[0] == "ok"), (name, row, line)
            if want[0] == "ok":
                values = [int(z3.is_true(g)) if z3.is_bool(g) else g.as_long() for g in got[1:]]
                assert values == list(map(int, want[1:])), (name, row, line, values)
    return f"{len(jobs)} method calls on 64-bit values agree, {panics} of them panic"


def replayed(mutant, f, out):
    """The number of events in a FAIL trace that violates the mutant and not the original."""
    assert out.startswith("FAIL "), out
    trace = out[5:].split(" queries")[0].split()
    if mutant != "none":
        assert "VIOLATION" in native(mutant, "replay", f, *trace), trace
        assert native("none", "replay", f, *trace).splitlines()[-1] == "SAFE", trace
    return len(trace) - f - 1


def main():
    start = time.perf_counter()

    def print(*a):
        builtins.print(f"[{time.perf_counter()-start:5.1f} s]", *a, flush=True)
    build()
    print(methods(30 if QUICK else 400))
    try:
        lia.translate(z3.BitVec("a", 8) * z3.BitVec("b", 8))
        raise AssertionError("unsupported operator accepted")
    except ValueError:
        pass
    for f, bound in ((1, 2), (2, 1)) if QUICK else ((1, 3), (2, 1), (3, 1)):
        for bv in (False, True) if f == 1 or f == 2 and not QUICK else (False,):
            every = 7 if f == 3 else 1  # one event in seven, to save time
            wrong, total = differential(f, bound, bv, every=every)
            assert wrong == 0 and total, (f, bound, wrong)
            print(f"F={f} N={bound} {'bit vectors' if bv else 'integers'}: {total} native steps agree" + ", one in 7" * (every > 1))
    for mutant in ("follower", "commit"):
        wrong, total = differential(1, 2, False, mutant)
        assert wrong
        print(f"{mutant} mutant: the same comparison finds {wrong} of {total} steps wrong")

    for f in range(1, 5):
        assert native("none", "rule", f, 4 if QUICK else 6).startswith("PASS")
        assert native("none", "lemma", f, 4).startswith("PASS")
    print("the hand-written commit rule equals the real Configuration::committed_index")

    for f, bound in ((1, 4), (2, 2), (3, 1)) if QUICK else ((1, 8), (2, 3), (3, 2), (4, 1)):
        counts = native("none", "symmetry", f, bound).split()
        full, small = (int(c.split("=")[1]) for c in counts)
        plain = native("none", "stateright", f, bound).split()
        assert plain == [f"states={full}", "violation=None"], (plain, counts)
        assert f"states={small} " in native("none", "bfs", f, bound)
        print(f"F={f} N={bound}: Stateright and our search visit {full} states, {small} up to symmetry")

    for f in (1, 2) if QUICK else range(1, 5):
        reached = native("none", "bfs", f, 2)
        want = "{0, 1}" if f == 1 else "{0, 1, 2}"
        assert f"progress_states={want} max_committed=2" in reached, reached
        for goal, mark in (("replicate", "state: Replicate"), ("commit", "committed: 1"), ("snapshot", "state: Snapshot")):
            out = smt.main("bmc", f, 4 if goal == "snapshot" and f > 2 else 3, f"--cover={goal}")
            if (f, goal) == (1, "snapshot"):
                assert out.startswith("PASS")
            else:
                assert out.startswith("COVER"), out
                *_, last, verdict = native("none", "replay", f, *out.split()[1:]).splitlines()
                assert verdict == "SAFE" and mark in last, last
    print("Probe, Replicate, Snapshot (from F=2 on) and commits are reached natively and in Z3")

    for f in (2,) if QUICK else range(1, 5):
        for mutant in list(MUTANTS)[1:]:
            shortest = replayed(mutant, f, native(mutant, "bfs", f, 3).strip())
            assert f"violation=Some({shortest})" in native(mutant, "stateright", f, 1 if f > 2 else 2)
            option = f"--mutant={mutant}"
            exact = [smt.main("bmc", f, 3, option), smt.main("kind", f, 4, option)] + (
                [smt.main("ctl-bmc", f, 3, option)] if f < 4 else [])
            assert all(replayed(mutant, f, out) == shortest for out in exact), (exact, shortest)
            for out in (compose.main("smt", f, option), compose.main("native", f, 3, option)):
                replayed(mutant, f, out)
            for mode in ("inv", "ctl-inv"):
                assert not smt.main(mode, f, option).startswith("PASS")
            print(f"F={f} {mutant} mutant: found by every method, replayed, shortest {shortest} events")

    facts, _ = contract.follower("none")
    assert facts == tuple(compose.by_enumeration(1, 4, "none")[0])
    print(f"Z3 for 64 bits and enumeration up to 4 give the same {len(facts[1])} classes and {len(facts[2])} edges")
    assert compose.main("smt", 2, "--mutant=weak").startswith("UNKNOWN")
    init, states, edges = facts
    snapshot = (2, False, 0, True)
    spurious = edges | {((snapshot, False), False, (snapshot, True))}
    assert compose.explore(2, init, states | {(snapshot, True)}, spurious)[1]
    print("a weakened invariant gives UNKNOWN, a spurious class edge gives a bad abstract cluster")


if __name__ == "__main__":
    main()
