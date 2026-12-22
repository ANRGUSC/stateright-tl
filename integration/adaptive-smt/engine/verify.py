"""Differentially check the full concrete prefix tree and exclude extra symbolic edges."""
import subprocess
from pathlib import Path
import sys
import z3
from hybrid import Region, build, run, rust, MODELS, validate


def differential(scope):
    # Rust enumerates the concrete tree. At each prefix, Z3 must admit the
    # observed state and cannot admit a different state or property value.
    out = subprocess.check_output(rust(scope, "tree"), text=True)
    tree = {}
    children = {}
    for line in out.splitlines():
        prefix, fields = line.split("|")
        path = tuple(map(int, prefix.split()))
        assert path not in tree
        tree[path] = list(map(int, fields.split()))
        if path:
            children.setdefault(path[:-1], []).append(path[-1])
    region = Region(scope)
    checked = 0
    for depth in range(scope[2]+1):
        rows = [path for path in tree if len(path) == depth]
        assert rows
        if depth:
            region.extend()
        bad = region.bad()
        for path in rows:
            v = tree[path]
            s = region.s
            s.push()
            s.add(*(a == i for a, i in zip(region.actions, path)))
            assert s.check() == z3.sat, path
            s.add(z3.Or(region.phase != v[0], bad != bool(v[-1]),
                        *(x != y for x, y in zip(region.data, v[1:4]))))
            assert s.check() == z3.unsat, path
            s.pop()
            checked += 1
        if depth:
            # Exclude an action outside the concrete list after each valid prefix.
            for path, enabled in children.items():
                if len(path) == depth-1:
                    s = region.s
                    s.push()
                    s.add(*(a == i for a, i in zip(region.actions, path)))
                    s.add(*(region.actions[-1] != i for i in enabled))
                    assert s.check() == z3.unsat
                    s.pop()
    assert checked == len(tree)
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("validation needs Python assertions enabled")
    build(Path(sys.argv[1]))
    for name in MODELS[:-1]:
        for mutant in (False, True):
            scope = (name, 3, 3, mutant)
            count = differential(scope)
            want = "VIOLATION" if mutant else "BOUNDED_SAFE"
            for mode in ("bfs", "smt", "auto"):
                r = run(scope, mode)
                assert r["result"] == want and not r["errors"], r
            print(name, mutant, count, want, flush=True)
    assert run(("allocation", 10, 10, False), budget=0)["result"] == "UNKNOWN"
    try:
        validate(("lock", 3, 3, False), "smt", "FAIL [0]")
    except ValueError:
        pass
    else:
        raise AssertionError("accepted bogus witness")
    r = run(("malachite", 10, 10, False), delay=0, solver_ms=1)
    assert r["winner"] == "bfs" and "smt" in r["errors"], r
    print("timeout, false witness rejection and fallback passed")
