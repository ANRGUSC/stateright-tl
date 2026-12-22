"""Correctness checks for both halves. Every line it prints is a check that ran."""
from itertools import product
import json
import random
import subprocess

import numpy as np
import z3

import frontier as F
import hw
from sims import SIMS


# ---- A. frontier hand-off --------------------------------------------------
def rows(cmd, scope, k):
    out = subprocess.check_output(F.native(cmd, scope, k), text=True).splitlines()
    return [tuple(map(int, x.split())) for x in out[1:]]


def test_layers():
    """The frontier against distances read off the original binary's full action tree. Then
    the depth at which each BFS first sees a mutant's violation against that same tree."""
    from hybrid import rust
    from run import native as extracted
    n = 0
    for name in ("allocation", "queue"):
        best = {(0, 0, 0, 0): 0}
        for line in subprocess.check_output(rust((name, 3, 4, False), "tree"), text=True).splitlines():
            path, state = line.split("|")
            key = tuple(map(int, state.split()))[:4]
            best[key] = min(best.get(key, 99), len(path.split()))
        for k in range(5):
            assert sorted(rows("frontier", (name, 3, 0, False), k)) == sorted(s for s, d in best.items() if d == k)
            n += 1
    for name, size in (("allocation", 5), ("queue", 4), ("raft", 64), ("reno", 64)):
        for k in range(8):      # Stateright also generates distance k + 1, without checking it
            got = subprocess.check_output(F.native("bfs", (name, size, 0, False), k), text=True)
            assert got.strip() == f"PASS {len(rows('visited', (name, size, 0, False), k + 1))}"
            n += 1
    seen = []
    for name, size in (("allocation", 4), ("queue", 4), ("raft", 8), ("reno", 8)):
        scope = (name, size, 4, True)
        tree = subprocess.check_output((extracted if name in F.EXTRACTED else rust)(scope, "tree"), text=True)
        lines = [x.split("|") for x in tree.splitlines()]
        shortest = min(len(path.split()) for path, state in lines if state.split()[-1] != "0")
        for k in range(6):      # neither BFS may miss a violation at distance exactly k
            for cmd in ("bfs", "layered", "frontier"):
                got = subprocess.check_output(F.native(cmd, scope, k), text=True)
                assert got.startswith("FAIL") == (k >= shortest), (cmd, scope, k)
                n += 1
        seen.append(f"{name}@{shortest}")
    return f"{n} comparisons, mutants first seen exactly at " + ", ".join(seen)


def test_start_and_step():
    """All solutions of 'start, one step' equal the native triples (start, action, next)."""
    n = 0
    for scope, k in ((("allocation", 3, 9, False), 2), (("queue", 3, 9, False), 2), (("raft", 8, 9, False), 1),
                     (("reno", 8, 9, False), 1)):
        states, native = rows("frontier", scope, k), set()
        for s in states:
            path = subprocess.check_output(F.native("path", scope, k, *s), text=True)
            path = json.loads(path)
            for a in range(9 if scope[0] == "allocation" else 8):
                out = subprocess.check_output(F.native("replay", scope, *path, a), text=True)
                native.add((s, a, tuple(json.loads(out[2:]))))
        for encoding in ("or", "table", "box"):
            m = F.Bounded(scope)
            m.begin(states, encoding)
            m.advance()
            after = m.m.state.values() if m.extracted else [m.m.phase, *m.m.data]
            after = [z3.If(v, z3.BitVecVal(1, 64), z3.BitVecVal(0, 64)) if z3.is_bool(v) else v for v in after]
            terms, got = [*m.fields, m.m.actions[0], *after], set()
            f = len(m.fields)
            while encoding != "box" and m.s.check() == z3.sat:
                v = [m.s.model().eval(t, model_completion=True) for t in terms]
                m.s.add(z3.Or(*(t != x for t, x in zip(terms, v))))
                x = [t.as_long() for t in v]
                got.add((tuple(x[:f]), x[f], tuple(x[f + 1:])))
            if encoding == "box":           # may contain more, must contain every native triple
                for s, a, t in native:
                    assert m.s.check(*(e == v for e, v in zip(terms, [*s, a, *t]))) == z3.sat
            else:
                assert got == native
            n += len(native)
    return f"{n} start/step triples"


def test_handoff_verdicts():
    """Same shortest violation depth for every k and encoding, all replayed natively."""
    n = spurious = 0
    for name, size in (("allocation", 4), ("queue", 4), ("raft", 16), ("reno", 16)):
        shortest = len(F.solve((name, size, 12, True), "bfs")["actions"])
        for k in range(shortest + 1):
            for e in ("or", "table", "box", "visited-table"):
                r = F.solve((name, size, max(shortest, k + 1), True), e, k)
                assert r["result"] == "VIOLATION" and F.replay((name, size, 12, True), r["actions"]), r
                assert r["by"] == ("bfs" if k >= shortest else "smt")
                if k < shortest - 1:
                    assert F.solve((name, size, shortest - 1, True), e, k)["result"] == "BOUNDED_SAFE"
                n += 1
        assert F.race((name, size, 12, True))["result"] == "VIOLATION"
    for scope in (("allocation", 5, 6, False), ("queue", 4, 7, False), ("raft", 64, 5, False), ("reno", 64, 5, False)):
        for k in range(scope[2]):
            for e in ("or", "table", "box", "visited-box"):
                r = F.solve(scope, e, k)
                assert r["result"] in ("BOUNDED_SAFE", "SAFE_UNBOUNDED"), r
                spurious += r["spurious"]
                n += 1
    assert spurious
    return f"{n} hand-off runs, {spurious} spurious box witnesses caught and discarded"


# ---- B. hardware ----------------------------------------------------------
def inputs(sim):
    return {k: sim.W if w == "W" else w for k, w in sim.inputs.items()}


def evaluator(net):
    """Concrete run of exactly the Z3 terms the proofs use."""
    out = z3.Concat(*(net.z(net.next[r]) for r in net.regs), *(net.z(b) for b in net.bads), z3.BitVecVal(0, 1))
    names = {r: n for n, r in net.states.items()}
    def run(state, ins):
        subs = [(net.z(r), z3.BitVecVal(state[names[r]], net.width[r])) for r in net.regs]
        subs += [(net.z(i), z3.BitVecVal(ins[n], net.width[i])) for n, i in net.inputs.items()]
        v = z3.simplify(z3.substitute(out, *subs)).as_long() >> 1
        bad = v & (1 << len(net.bads)) - 1
        v >>= len(net.bads)
        after = {}
        for r in reversed(net.regs):
            after[names[r]] = v & (1 << net.width[r]) - 1
            v >>= net.width[r]
        return after, bad != 0
    return run


SMALL = dict(fifo=(2, 1, {}), arbiter=(2, 1, dict(BL=2)), pipe=(1, 2, {}), credit=(2, 2, {}))


def test_simulators(quick):
    rng, n, closed = random.Random(0), 0, 0
    for design, bug in product(SIMS, (0, 1)):
        size, w, extra = SMALL[design]
        for scope, cap in (((size, w), 300 if quick else 4000), ((5, 9), None)):
            params = extra if cap else {}
            net = hw.Net(hw.build(design, *scope, bug, **params)[0])
            sim, run = SIMS[design](*scope, bug, **params), evaluator(net)
            assert sim.widths() == {k: net.width[i] for k, i in net.states.items()}, design
            assert inputs(sim) == {k: net.width[i] for k, i in net.inputs.items()}, design
            def compare(state, ins):
                sim.s = dict(state)
                bad = sim.step(**ins)
                assert (sim.s, bad) == run(state, ins), (design, scope, state, ins)
                return sim.s
            if cap:         # every input in every reachable state (up to cap states)
                todo, seen = [dict(sim.s)], set()
                for s in todo:
                    if len(todo) >= cap:
                        break
                    seen = seen or {tuple(s.values())}
                    for v in product(*(range(2**b) for b in inputs(sim).values())):
                        t = compare(s, dict(zip(inputs(sim), v)))
                        n += 1
                        if tuple(t.values()) not in seen:
                            seen.add(tuple(t.values()))
                            todo.append(t)
                else:
                    closed += 1
            else:           # arbitrary, mostly unreachable states
                for _ in range(300):
                    compare({k: rng.getrandbits(b) for k, b in sim.widths().items()},
                            {k: rng.getrandbits(b) for k, b in inputs(sim).items()})
                    n += 1
    return f"{n} simulator vs yosys/Z3 transitions, {closed} of 8 smallest scopes covered exhaustively"


def lemma_for(net, design, n, method):
    names = hw.control(design, n)
    states = net.explore(names)
    return names, states, (hw.raw_lemma if method == "raw" else hw.cube_lemma)(net, names, states)


def replays(sim, witness):
    """The simulator must flag the last cycle of the witness and no earlier one."""
    regs, rows = witness
    assert all(regs[k] == v for k, v in sim.s.items() if k in regs and k in hw.control(
        type(sim).__name__.lower(), sim.N))
    sim.s = dict(regs)
    return [sim.step(**row) for row in rows] == [False] * (len(rows) - 1) + [True]


def test_bugs():
    found = []
    for design in SIMS:
        btor, aig = hw.build(design, 4, 8, 1)
        net, cycles = hw.Net(btor), set()
        for method in ("plain", "raw", "cubes"):
            lemma = None
            if method != "plain":
                lemma = lemma_for(net, design, 4, method)[2]
                lemma.certify()
            w = hw.bmc(net, 12, lemma)
            assert w and replays(SIMS[design](4, 8, 1), w), (design, method)
            assert hw.bmc(net, len(w[1]) - 2, lemma) is None
            assert hw.induction(net, lemma) == ("VIOLATION", len(w[1]) - 1)
            cycles.add(len(w[1]) - 1)
        assert len(cycles) == 1
        if hw.ABC.exists():
            verdict, out = hw.abc_pdr(aig, 20)
            assert verdict == "VIOLATION" and f"asserted in frame {min(cycles)}" in out
        found.append(f"{design}@{cycles.pop()}")
    return "bugs found with and without the lemma, replayed in the simulator: " + ", ".join(found)


def walk(design, net, bug, steps):
    """Control words seen on a random simulator run, in the lemma's packing."""
    rng, sim, words = random.Random(1), SIMS[design](4, 8, bug), set()
    for _ in range(steps):
        word = at = 0
        for name in hw.control(design, 4):
            word |= sim.s[name] << at
            at += net.width[net.states[name]]
        words.add(word)
        sim.step(**{k: rng.getrandbits(b) for k, b in inputs(sim).items()})
    return words


def test_lemmas():
    rejected = harmless = 0
    for design in SIMS:
        net = hw.Net(hw.build(design, 4, 8, 0)[0])
        seen = walk(design, net, 0, 3000)
        for method in ("raw", "cubes"):
            names, states, lemma = lemma_for(net, design, 4, method)
            lemma.certify()
            assert seen <= set(map(int, states))
            assert hw.induction(net, lemma, 3)[0] == ("UNDECIDED" if design == "credit" else "PROVED")
            # Too small: remove one state that the simulator really visits.
            for victim in random.Random(2).sample(sorted(seen), 3):
                fewer = states[states != np.uint64(victim)]
                try:
                    wrong = (hw.raw_lemma if method == "raw" else hw.cube_lemma)(net, names, fewer)
                    wrong.certify()
                except hw.Rejected:
                    rejected += 1
                else:
                    # The cubes may not mention the missing state at all. Then the lemma is
                    # still true, and accepting it is right. A raw set has no such excuse.
                    word = z3.BitVec("word", lemma.width)
                    assert method == "cubes"
                    for v in seen:
                        assert all(z3.is_true(z3.simplify(z3.substitute(
                            p(word), (word, z3.BitVecVal(v, lemma.width))))) for p in wrong.parts)
                    harmless += 1
        # A clause that is simply false must fail too, however it was derived.
        lemma.parts.append(lambda w: w != victim)
        try:
            lemma.certify()
        except hw.Rejected:
            rejected += 1
        else:
            raise AssertionError("false clause accepted")
    # What the certificate prevents: a set that forgets the FIFO can fill up hides a real bug.
    net, names = hw.Net(hw.build("fifo", 4, 8, 1)[0]), hw.control("fifo", 4)
    states, full = net.explore(names), sum(net.width[net.states[k]] for k in ("wp", "rp", "tp"))
    lie = hw.raw_lemma(net, names, [v for v in states if not int(v) >> full & 1])
    assert hw.bmc(net, 12, lie) is None and hw.bmc(net, 12) is not None
    try:
        lie.certify()
    except hw.Rejected:
        rejected += 1
    else:
        raise AssertionError("wrong lemma accepted")
    return (f"{rejected} wrong lemmas rejected, one of which would have hidden the FIFO bug, "
            f"{harmless} accepted that still admit every visited state")


def main(quick):
    z3.set_param("timeout", 60000)
    for name, check in (("layers", test_layers), ("start/step", test_start_and_step),
                        ("hand-off", test_handoff_verdicts), ("simulators", lambda: test_simulators(quick)),
                        ("bugs", test_bugs), ("lemmas", test_lemmas)):
        print(f"ok {name}: {check()}", flush=True)
    if not hw.ABC.exists():
        print("SKIPPED: ABC cross-check (no binary)")


if __name__ == "__main__":
    import sys
    main("--quick" in sys.argv)
