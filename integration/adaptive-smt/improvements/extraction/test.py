"""Differential and negative tests. `python test.py [--quick]` after building."""
import itertools
import random
import subprocess
import sys

import z3

import check
from components import HERE, MUTANTS, SPECS, program
from generate import BIN, build
from lowering import INTS, UNIT, Component, Lower, Program, Unsupported, bits, term

QUICK = "--quick" in sys.argv


def synthetic():
    return Program([(HERE / "tests/synthetic.rs").read_bytes()])


class Method:
    """One extracted method as a native call and as a Z3 term, over the same flat inputs."""

    def __init__(self, module, c, name):
        self.key, params = f"{module} {c.name}::{name}", c.params(name)
        fn = c.p.get("fn", name, None, c.name)
        me = any(k.type == "self_parameter" for k in fn.node.child_by_field_name("parameters").named_children)
        self.inputs = {f"self.{k}": t for k, t in c.scalars().items()} if me else {}
        state = {k: term(f"self.{k}", t) for k, t in c.scalars().items()} if me else None
        args = []
        for n, ty in params:
            one = {k: term(f"{n}.{k}", t) for k, t in c.scalars(ty).items()} if ty != "opaque" else None
            if one:
                self.inputs |= {f"{n}.{k}": t for k, t in c.scalars(ty).items()}
            args.append(one if ty[0] == "struct" else one and one[""])
        new, ret, guard = c.call(name, state, args)
        outs = [*new.values(), *(ret.values() if isinstance(ret, dict) else [] if ret is None else [ret])]
        # The native side prints a signed value in decimal, so remember which outputs are signed.
        ty = fn.node.child_by_field_name("return_type")
        types = [*(c.scalars().values() if me else []), *(c.scalars(c.p.type(ty, c.name)).values() if ty else [])]
        self.signed = [t in INTS and INTS[t][1] for t in types]
        assert len(types) == len(outs)
        self.vars = [term(n, t) for n, t in self.inputs.items()]
        self.domains = [len(c.p.variants(t[1], None)[0]) if t[0] == "enum" else 2 if t == "bool" else 1 << bits(t)
                        for t in self.inputs.values()]
        # Evaluate all outputs in one substitution by bundling them in an uninterpreted term.
        sort = z3.DeclareSort("Bundle")
        self.bundle = z3.Function("bundle", *(o.sort() for o in [guard, *outs]), sort)(guard, *outs)

    def symbolic(self, row):
        pairs = [(v, z3.BoolVal(bool(x)) if z3.is_bool(v) else z3.BitVecVal(x, v.size()))
                 for v, x in zip(self.vars, row)]
        guard, *outs = z3.simplify(z3.substitute(self.bundle, *pairs)).children()
        if not z3.is_true(guard):
            assert z3.is_false(guard), guard
            return "panic"
        vals = [int(z3.is_true(o)) if z3.is_bool(o) else o.as_signed_long() if s else o.as_long()
                for o, s in zip(outs, self.signed)]
        return " ".join(["ok", *map(str, vals)])

    def line(self, row):
        """Signed inputs are parsed as signed decimals."""
        return " ".join([self.key, *(str(x - (1 << bits(t)) if t in INTS and INTS[t][1] and x >> bits(t)-1 else x)
                                     for x, t in zip(row, self.inputs.values()))])


def native(lines):
    out = subprocess.run([BIN, "calls"], input="\n".join(lines) + "\n", text=True,
                         stdout=subprocess.PIPE, check=True).stdout.splitlines()
    assert len(out) == len(lines)
    return out


def compare(m, rows):
    """(cases, panics), or raises on the first difference."""
    got = native([m.line(r) for r in rows])
    for r, g in zip(rows, got):
        s = m.symbolic(r)
        assert s == g, f"{m.line(r)}: native {g}, symbolic {s}"
    return len(rows), got.count("panic")


def random_rows(m, n, rng):
    """Full-width values, mixing uniform bits, uniform magnitudes and the edges of the domain."""
    def pick(size, row):
        near = row and rng.choice(row)
        k = rng.randrange(5)
        x = (rng.randrange(size) if k == 0 else rng.randrange(min(size, 5)) if k == 1 else
             size - 1 - rng.randrange(min(size, 5)) if k == 2 else
             rng.randrange(1 << rng.randrange(1, max(2, size.bit_length()))) if k == 3 else
             (near or 0) + rng.randrange(-1, 2))
        return x % size
    rows = []
    for _ in range(n):
        row = []
        for size in m.domains:
            row.append(pick(size, row))
        rows.append(row)
    return rows


def reachable(name, inputs):
    """Every event in every state reachable with small inputs (quick: a quarter of them),
    compared field by field."""
    c = Component(program(name), "Sys")
    m = Method(name, c, "step")
    init, = native([f"{name} Sys::init"])
    first = list(map(int, init.split()[1:]))
    assert first == [int(z3.is_true(v)) if z3.is_bool(v) else v.as_long() for v in c.call("init", None)[1].values()]
    events = [(k, x, y) for k, (_, n) in enumerate(SPECS[name][4])
              for x in range(inputs if n else 1) for y in range(inputs if n > 1 else 1)]
    seen, layer, cases, layers, fired = {tuple(first)}, [tuple(first)], 0, [1], set()
    while layer:
        rows = [(*s, *e) for s in layer for e in events]
        cases += compare(m, rows[::4 if QUICK else 1])[0]
        layer = []
        for row, g in zip(rows, native([m.line(r) for r in rows])):
            *s, enabled = map(int, g.split()[1:])
            if enabled:
                fired.add(row[-3])
            if enabled and tuple(s) not in seen:
                seen.add(tuple(s))
                layer.append(tuple(s))
        layers.append(len(seen))
    assert len(fired) == len(SPECS[name][4]), "an event never fires"
    # Counts only show what was generated. main() tests that the last layer is evaluated.
    for d in range(1, len(layers)):
        out = subprocess.check_output([BIN, "bfs", name, str(inputs), str(d)], text=True)
        assert f"PASS states={layers[d]} " in out, (d, layers, out)
    out = subprocess.check_output([BIN, "bfs", name, str(inputs), "0"], text=True)
    assert f"PASS states={len(seen)} " in out
    return cases, len(seen)


REJECTED = {  # a body of fn f(&mut self, x: u64) -> u64, and the construct the error must name
    "while x > 0 { }\n x": "while_expression",
    "for i in 0..3 { self.a = i; }\n x": "for_expression",
    "let mut n = 0;\n n + x": "untyped literal",
    "let c = |y: u64| y;\n x": "closure_expression",
    "self.v.len() as u64": "field of unsupported type Vec<u64>",
    "self.v = Vec::new();\n x": "field of unsupported type Vec<u64>",
    "let y = &mut self.a;\n *y = 1;\n x": "&mut borrow",
    "self.a.pow(2)": "method pow",
    "let (a, b) = (x, x);\n a": "tuple_expression",
    "assert!(x > 0);\n x": "macro assert!",
    "trace!(\"{}\", self.g());\n x": "computed argument",
    "#[cfg(test)]\n return 1;\n x": "attribute_item",
    "match x { Unknown => 1, _ => 2 }": "unknown name",
    "let N: u64 = 3;\n match x { N => 1, _ => 2 }": "unknown name in a pattern",
    "unsafe { x }": "unsafe_block",
    "'a: { break 'a x }": "label",
    "self.f(x)": "recursion",
    "(x as f64) as u64": "type f64",
    "x as u8 as char as u64": "type char",
    "if let Some(y) = x.checked_add(1) && y > 2 { y } else { x }": "let chain",
    "std::mem::size_of::<u64>() as u64": "call through generic_function",
    "outside(x)": "unknown fn outside",
    "self.t.0": "field of unsupported",
    "x.checked_add(1)?": "try_expression",
    "loop { return x; }": "loop_expression",
}


def rejections():
    for body, reason in REJECTED.items():
        src = f"struct T(u64); struct R {{ a: u64, v: Vec<u64>, t: T }}\nimpl R {{\nfn g(&self) -> u64 {{ 1 }}\nfn f(&mut self, x: u64) -> u64 {{\n{body}\n}}\n}}"
        c = Component(Program([src], ignored_macros=["trace"]), "R")
        try:
            c.call("f", c.fresh("s")[0], [z3.BitVec("x", 64)])
        except Unsupported as e:
            assert reason in str(e) and e.line >= (4 if "recursion" in reason else 5), (body, str(e))
        else:
            raise AssertionError(f"accepted: {body}")
    return len(REJECTED)


def broken_lowerings(rows):
    """The synthetic functions must notice each of these plausible mistakes."""
    def path_only(self, saved):
        self.path = saved
    arith, resize = Lower.arith, Lower.resize

    def left_first(self, n, want):
        x = self.expr(n.child_by_field_name("left"))
        y = self.expr(n.child_by_field_name("right"))
        self.store(self.place(n.child_by_field_name("left")),
                   self.binary(n.child_by_field_name("operator").text.decode()[:-1], x, y, n), n)
        return UNIT
    broken = {
        "return does not stop later statements": ("rejoin", path_only),
        "guards ignore the path": ("require", lambda self, ok: self.guards.append(ok)),
        "casts never sign-extend": ("resize", lambda self, x, b: resize(self, x._replace(ty="u" + x.ty[1:]), b)),
        "signed overflow unchecked": ("arith", staticmethod(
            lambda op, x, y, b, s, n: (z3.BoolVal(True) if s and op in "+-*" else arith(op, x, y, b, s, n)[0],
                                       arith(op, x, y, b, s, n)[1]))),
        "compound assignment reads the left side first": ("x_compound_assignment_expr", left_first),
    }
    for what, (attr, bad) in broken.items():
        good = Lower.__dict__[attr]
        setattr(Lower, attr, bad)
        caught = []
        try:
            for name, r in rows.items():
                try:
                    compare(Method("synthetic", Component(synthetic(), "S"), name), r[:150])
                except AssertionError:
                    caught.append(name)
        finally:
            setattr(Lower, attr, good)
        assert caught, what
        print(f"  caught: {what} (by {len(caught)}, e.g. {caught[0]})")


def replay(name, trace):
    out = subprocess.check_output([BIN, "replay", name, *trace.split()], text=True)
    assert out.endswith("VIOLATION\n"), out
    return out


def outside_adapter():
    """Call sequences the harness excludes because the surrounding upstream code does not
    produce them. Each breaks a harness property, natively, on unmodified code."""
    def run(module, typ, state, *calls):
        c, trace = Component(program(module), typ), []
        for name, *args in calls:
            m = Method(module, c, name)
            out, = native([m.line([*state, *args])])
            state = list(map(int, out.split()[1:]))[:len(state)] if out != "panic" else out
            trace.append(f"{name}({', '.join(map(str, args))})")
        print(f"  {typ}: {'; '.join(trace)} -> {state if state == 'panic' else dict(zip(c.scalars(), state))}")
        return state
    print("sequences excluded by the adapters:")
    s = [int(x) for x in native(["raft Progress::new 1 2"])[0].split()[1:]]
    s = run("raft", "Progress", s, ("maybe_update", 3), ("optimistic_update", 1))
    assert s[0] >= s[1]  # matched >= next_idx: raft.rs only sends entries from next_idx on
    s = [int(x) for x in native(["reno Reno::new"])[0].split()[1:]]
    s = run("reno", "Reno", s, ("on_loss", 200 * 1024), ("on_ack", 1, 0))
    assert s[0] > s[3]  # cwnd > rwnd: needs more than twice the receive window in flight
    s = [int(x) for x in native(["rtt Sys::init"])[0].split()[1:-1]]
    assert run("rtt", "RttEstimator", s, ("sample", 1 << 29), ("sample", 1 << 29)) == "panic"


def main():
    methods = build(synthetic())
    rng = random.Random(20240607)
    print("rejections naming construct and line:", rejections())
    print("stub Inflights equals upstream over", subprocess.check_output([BIN, "stub"], text=True).strip(), "operations")

    n = 100 if QUICK else 1000
    counts, saved = {}, {}
    for module, done in methods.items():
        if module.endswith("_mutant"):
            continue
        p = synthetic() if module == "synthetic" else program(module)
        for owner, name in done:
            m = Method(module, Component(p, owner), name)
            rows = random_rows(m, n, rng) if m.inputs else [[]]
            counts[module, owner, name] = compare(m, rows)
            if module == "synthetic" and owner == "S":
                saved[name] = rows
    total, panics = (sum(x) for x in zip(*counts.values()))
    print(f"random full-width: {len(counts)} methods, {total} calls, {panics} native panics all matched by guards")

    grid = ["signed_ops", "and_guard", "or_guard", "signed_mul", "narrow_then_widen", "unwrap", "saturating", "unsigned_abs"]
    done = 0
    for name in grid:
        m = Method("synthetic", Component(synthetic(), "S"), name)
        first = "self.i" if "signed" in name else "self.a"
        i, j = list(m.inputs).index(first), len(m.vars) - 1
        # Every pair for the first three, otherwise a grid that still contains 0 and 255.
        step = 15 if QUICK else 1 if name in grid[:3] else 3
        rows = []
        for x, y in itertools.product(range(0, 256, step), repeat=2):
            row = [0] * len(m.vars)
            row[i], row[j] = x, y
            rows.append(row)
        done += compare(m, rows)[0]
    print(f"8-bit input pairs: {len(grid)} functions, {done} calls")

    for name, inputs in (("raft", 3), ("reno", 2), ("rtt", 6)) if QUICK else (("raft", 4), ("reno", 3), ("rtt", 12)):
        cases, states = reachable(name, inputs)
        print(f"{name}: {cases} events ({'1 in 4' if QUICK else 'all'}) in all {states} states reachable "
              f"with inputs < {inputs}, BFS counts agree at every depth")

    # Upstream's test_rtt_estimator: this RTO sequence follows from repeated 2000 ms samples.
    expected = [6000, 5000, 4252, 3692, 3272, 2956, 2720, 2540, 2408, 2308, 2232, 2176, 2132, 2100,
                2076, 2060, 2048, 2036, 2028, 2024, 2020, 2016, 2012, 2012]
    c = Component(program("rtt"), "RttEstimator")
    s = {k[2:]: v for k, v in check.system("rtt").call("init", None)[1].items() if k.startswith("e.")}
    for rto in expected:
        s, _, guard = c.call("sample", s, [2000])
        assert z3.is_true(guard) and s["rto"].as_long() == rto
    # Upstream's test_progress_become_probe: (state, pending_snapshot) to next_idx.
    c = Component(program("raft"), "Progress")
    base = {k: 0 for k in c.scalars()} | {"matched": 1, "next_idx": 5}
    for state, pending, want in ((1, 0, 2), (2, 10, 11), (2, 0, 2)):
        s, _, _ = c.call("become_probe", base | {"state": state, "pending_snapshot": pending})
        assert s["next_idx"].as_long() == want and s["state"].as_long() == 0
    print("upstream examples reproduced")

    for name in MUTANTS:
        shallow = subprocess.check_output([BIN, "bfs", name + "_mutant", "4", "0"], text=True)
        assert shallow.startswith("FAIL"), shallow
        length = len(shallow.split()) - 1
        assert check.main("bmc", name, "4", str(length-1), "--mutant").startswith("PASS")
        # Bounded BFS must evaluate the last layer: safe just below the bound, caught at it.
        for depth in range(1, length+1):
            out = subprocess.check_output([BIN, "bfs", name + "_mutant", "4", str(depth)], text=True)
            assert out.startswith("FAIL" if depth == length else "PASS"), (depth, out)
        found = check.main("bmc", name, "4", str(length), "--mutant")
        assert found.startswith("FAIL") and len(found.split()) - 1 == length, found
        replay(name + "_mutant", found[5:])
        # The strengthened induction must not go through either.
        assert not check.main("inv", name, "4", "1", "--mutant").startswith("PASS")
        print(f"{name} mutant: BFS {shallow[5:].strip()} | Z3 {found[5:]}, replayed, same length, bounded BFS agrees")

    # Where the arithmetic guards stop holding on the unmodified code.
    found = check.main("bmc", "rtt", str(1 << 32), "1")
    assert found.startswith("FAIL")
    print("rtt over the full u32 range:\n  " + replay("rtt", found[5:]).strip().replace("\n", "\n  "))
    outside_adapter()
    check.TIMEOUT_MS, old = 1, check.TIMEOUT_MS
    assert check.main("inv", "reno", "64", "1").startswith("UNKNOWN")
    check.TIMEOUT_MS = old
    print("a solver timeout is reported as UNKNOWN")
    print("deliberately broken lowerings:")
    broken_lowerings(saved)
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
