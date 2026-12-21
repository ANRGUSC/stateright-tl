"""Check all output fields at all small prefixes and test rejection paths."""
import itertools
import subprocess
import tempfile
from pathlib import Path

import z3
from lower import Lower, methods
from run import SOURCE, Extracted, build, native, run


def differential(scope):
    rows = subprocess.check_output(native(scope, "tree"), text=True).splitlines()
    concrete = {}
    for row in rows:
        path, values = row.split("|")
        actions = tuple(map(int, path.split()))
        assert actions not in concrete
        concrete[actions] = list(map(int, values.split()))
    _, size, depth, _ = scope
    t = Extracted(scope)
    checked = 0
    for d in range(depth+1):
        if d:
            t.extend()
        for path in itertools.product(range(size), repeat=d):
            fields = concrete.pop(path)
            # Transitions are functional terms over the input actions alone.
            # Ground every action, require the domain and guards, then evaluate
            # every bit of each output. Residual symbolic values fail closed.
            pairs = [(a, z3.BitVecVal(v, 64)) for a, v in zip(t.actions, path)]
            def ground(x):
                return z3.simplify(z3.substitute(x, *pairs))
            assert all(z3.is_true(ground(c)) for c in t.s.assertions()), path
            assert z3.is_true(ground(t.defined)), path
            for x, v in zip([*t.state.values(), t.bad], fields, strict=True):
                assert z3.is_true(ground(x == (bool(v) if z3.is_bool(x) else v))), (path, x, v)
            checked += 1
    assert not concrete
    return checked


def controls():
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "raft.rs").write_bytes((SOURCE / "raft.rs").read_bytes()+b" ")
        try:
            methods(Path(d), "raft")
        except ValueError as e:
            assert "revision" in str(e)
        else:
            raise AssertionError("accepted unpinned source")
    t = Extracted(("raft", 8, 1, False))
    lower = Lower(t.functions, t.state)
    lower.call("maybe_update", z3.BitVecVal(2**64-1, 64))
    assert z3.is_false(z3.simplify(z3.And(*lower.guards)))
    # The original four test_progress_update inputs exercise stale, equal,
    # increasing and beyond-next acknowledgments.
    for n, expected in [(2, (3,5,False)), (3, (3,5,False)),
                        (4, (4,5,True)), (5, (5,6,True))]:
        l = Lower(t.functions, t.state)
        advanced = l.call("maybe_update", z3.BitVecVal(n,64))
        assert (z3.simplify(l.state["matched"]).as_long(),
                z3.simplify(l.state["next_idx"]).as_long(),
                z3.is_true(z3.simplify(advanced))) == expected
    # Reproduce the first two RTOs in smoltcp's repeated_rto_holds_ssthresh.
    t = Extracted(("reno", 66, 2, False))
    for action in (65, 3):
        t.extend()
        t.s.add(t.actions[-1] == action)
        assert t.s.check() == z3.sat
        assert t.s.model().eval(t.state["ssthresh"]).as_long() == 16384
    assert run(("raft", 8, 4, False), budget=0)["result"] == "UNKNOWN"
    print("pin rejection, overflow guard, upstream examples and timeout passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    build()
    controls()
    for model, size, depth in (("raft", 8, 4), ("reno", 12, 3)):
        for mutant in (False, True):
            scope = model, size, depth, mutant
            count = differential(scope)
            for mode in ("bfs", "smt", "auto"):
                r = run(scope, mode)
                assert not r["errors"] and r["result"] == ("VIOLATION" if mutant else "BOUNDED_SAFE"), r
                print(model, count, mode, r["result"], r.get("actions", ""))
