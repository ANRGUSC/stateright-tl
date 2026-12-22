"""Explicit control reachability as a certified lemma for SMT hardware proofs.

    python3 hw.py prove fifo 8 32 --method cubes
    python3 hw.py bmc   fifo 8 32 --method plain --depth 12 --bug

The Verilog in rtl/ is compiled by yosys to BTOR2 (see build). One reader below gives
every net a Z3 term, the only thing verdicts rest on, and a numpy evaluation, used just
to guess the reachable control states. The guess is worthless until certify() accepts it.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time

import z3

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")     # numpy is loaded later, in explore

HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[3] / "target/handoff"
ABC = CACHE / "abc/abc"
FREE = 6        # widest net that may become a free input of the control projection


EXTEND = ("slice", "uext", "sext")     # one operand, then integer parameters


def control(design, n):
    """The registers a designer would call control. A wrong choice costs time, not soundness."""
    return dict(fifo=["wp", "rp", "tp", "full", "tv"],
                arbiter=["busy", "gnt", "own", "cnt", "qv"],
                pipe=["tb"] + [f"st[{i}].s.{r}" for i in range(n) for r in ("v", "t", "sv", "st")],
                credit=["fsm", "can"])[design]


def build(design, n, w, bug=0, **params):
    """Verilog -> BTOR2 (word level, for Z3) and AIGER (bit level, for ABC). Cached."""
    params = dict(N=n, W=w, BUG=bug, **params)
    CACHE.mkdir(parents=True, exist_ok=True)
    out = CACHE / "-".join([design, *(f"{k}{v}" for k, v in params.items())])
    btor, aig, src = out.with_suffix(".btor"), out.with_suffix(".aig"), HERE / f"rtl/{design}.v"
    if not aig.exists() or aig.stat().st_mtime < src.stat().st_mtime:
        sets = " ".join(f"-set {k} {v}" for k, v in params.items())
        tmp = aig.with_suffix(".tmp")
        # write_aiger silently frees the output of any cell it cannot map, so every cell must
        # be a gate. check -assert rules out undriven wires. Its remaining "undriven"
        # warnings then concern top-level inputs, which are free anyway.
        script = (f"read_verilog -sv -formal {src}; chparam {sets} {design}; prep -flatten -top {design}; "
                  f"chformal -lower; dffunmap; opt_clean; check -assert; write_btor {btor}; "
                  f"techmap; dffunmap; aigmap; opt_clean; "
                  f"select -assert-none t:* t:$_* %d t:$assert %d t:$scopeinfo %d; write_aiger -zinit {tmp}")
        # The environment that run.py creates is not on PATH.
        beside = Path(sys.executable).with_name("yowasp-yosys")
        r = subprocess.run([beside if beside.exists() else "yowasp-yosys", "-q", "-p", script],
                           capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError(r.stdout + r.stderr)
        tmp.rename(aig)
    return btor, aig


class TooWide(Exception):
    pass


class Net:
    def __init__(self, path):
        self.node, self.width, self.sorts = {}, {}, {}
        self.states, self.inputs, self.init, self.next, self.bads = {}, {}, {}, {}, []
        for line in Path(path).read_text().splitlines():
            t = line.split(";")[0].split()
            if not t:
                continue
            i, op = int(t[0]), t[1]
            if op == "sort":
                assert t[2] == "bitvec"
                self.sorts[i] = int(t[3])
            elif op == "bad":
                self.bads.append(int(t[2]))
            elif op in ("init", "next"):
                getattr(self, op)[int(t[3])] = int(t[4])
            elif op == "output":
                continue
            else:
                assert op != "constraint"
                self.width[i] = self.sorts[int(t[2])]
                if op in ("state", "input"):
                    table = self.states if op == "state" else self.inputs
                    self.node[i] = (op, [])
                    table[t[3] if len(t) > 3 else f"#{i}"] = i
                elif op == "const":
                    self.node[i] = (op, [int(t[3], 2)])
                elif op in ("zero", "one", "ones"):
                    self.node[i] = ("const", [dict(zero=0, one=1, ones=2**self.width[i] - 1)[op]])
                else:
                    self.node[i] = (op, list(map(int, t[3:6] if op in ("ite", "slice") else
                                                 [x for x in t[3:] if x.isdigit()])))
        self.inputs.pop("clk", None)
        self.regs = sorted(set(self.states.values()))
        assert set(self.next) == set(self.regs)
        self.memo = {}

    # ---- Z3 interpretation -------------------------------------------------
    def z(self, i):
        if i not in self.memo:
            op, a = self.node[i]
            w = self.width[i]
            if op in ("state", "input"):
                r = z3.BitVec(f"n{i}", w)
            elif op == "const":
                r = z3.BitVecVal(a[0], w)
            elif op == "slice":
                r = z3.Extract(a[1], a[2], self.z(a[0]))
            elif op == "uext":
                r = z3.ZeroExt(a[1], self.z(a[0])) if a[1] else self.z(a[0])
            elif op == "sext":
                r = z3.SignExt(a[1], self.z(a[0]))
            else:
                x = [self.z(k) for k in a]
                bit = {"eq": lambda p, q: p == q, "neq": lambda p, q: p != q, "ult": z3.ULT,
                       "ulte": z3.ULE, "ugt": z3.UGT, "ugte": z3.UGE}
                word = {"and": lambda p, q: p & q, "or": lambda p, q: p | q, "xor": lambda p, q: p ^ q,
                        "not": lambda p: ~p, "add": lambda p, q: p + q, "sub": lambda p, q: p - q,
                        "mul": lambda p, q: p * q,
                        "sll": lambda p, q: p << q, "srl": z3.LShR, "concat": z3.Concat,
                        "redor": z3.BVRedOr, "redand": z3.BVRedAnd,
                        "ite": lambda c, p, q: z3.If(c == 1, p, q)}
                r = z3.If(bit[op](*x), z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)) if op in bit else word[op](*x)
            self.memo[i] = r
        return self.memo[i]

    # ---- numpy interpretation, over control registers and free inputs only --
    def explore(self, names):
        """Reachable control states, every net without a control register being arbitrary."""
        import numpy as np
        U = np.uint64
        regs = [self.states[n] for n in names]
        offset, total = {}, 0
        for r in regs:
            offset[r], total = total, total + self.width[r]
        assert total <= 64
        dep, free = {}, {}

        def depends(i):
            if i not in dep:
                op, a = self.node[i]
                kids = [] if op in ("const", "input", "state") else a[:1] if op in EXTEND else a
                dep[i] = i in offset or any([depends(k) for k in kids])
            return dep[i]

        def constant(i):
            op, a = self.node[i]
            return op == "const" or op not in ("input", "state") and all(
                constant(k) for k in (a[:1] if op in EXTEND else a))

        def plan(i, seen):
            """Choose the free nets. TooWide climbs to the nearest net narrow enough to cut."""
            if i in seen or i in free or i in offset or constant(i):
                return
            op, a = self.node[i]
            if not depends(i) and self.width[i] <= FREE:
                # A function of one narrower net is cut at that net instead. Otherwise
                # onehot(pick) and pick would become unrelated free inputs.
                live = [k for k in (a[:1] if op in EXTEND else a) if not constant(k)]
                if op not in ("input", "state") and len(live) == 1 and self.width[live[0]] <= self.width[i]:
                    plan(live[0], seen)
                    seen.add(i)
                else:
                    free[i] = len(free)
                return
            try:
                if op in ("input", "state") or self.width[i] > 64:
                    raise TooWide
                before = dict(free)
                for k in a[:1] if op in EXTEND else a:
                    plan(k, seen)
            except TooWide:
                if self.width[i] > 1:
                    raise
                free.clear()
                free.update(before if op not in ("input", "state") else {})
                free[i] = len(free)
                return
            seen.add(i)
        seen = set()
        for r in regs:
            plan(self.next[r], seen)
        bits = sum(self.width[i] for i in free)
        assert bits <= 14, f"{bits} free input bits"
        combos, env, at = np.arange(1 << bits, dtype=U)[None, :], {}, 0
        for i in free:
            env[i] = combos >> U(at) & U(2**self.width[i] - 1)
            at += self.width[i]

        def ev(i, m):
            if i not in m:
                op, a = self.node[i]
                top = U(2**self.width[i] - 1)
                if op == "const":
                    r = U(a[0])
                elif op == "slice":
                    r = ev(a[0], m) >> U(a[2]) & top
                elif op == "uext":
                    r = ev(a[0], m)
                elif op == "sext":
                    low = U(self.width[a[0]])
                    r = ev(a[0], m)
                    r = np.where(r >> (low - U(1)) != U(0), r | top >> low << low, r)
                else:
                    x = [ev(k, m) for k in a]
                    if op in ("sll", "srl"):
                        big = x[1] >= U(self.width[i])
                        by = np.where(big, U(0), x[1])
                        r = np.where(big, U(0), (x[0] << by if op == "sll" else x[0] >> by) & top)
                    else:
                        r = {"and": lambda p, q: p & q, "or": lambda p, q: p | q, "xor": lambda p, q: p ^ q,
                             "not": lambda p: p ^ top, "add": lambda p, q: p + q & top,
                             "sub": lambda p, q: p + (~q + U(1)) & top,
                             "eq": lambda p, q: (p == q).astype(U), "neq": lambda p, q: (p != q).astype(U),
                             "ult": lambda p, q: (p < q).astype(U), "ugt": lambda p, q: (p > q).astype(U),
                             "ulte": lambda p, q: (p <= q).astype(U), "ugte": lambda p, q: (p >= q).astype(U),
                             "redor": lambda p: (p != U(0)).astype(U), "redand": lambda p: (
                                 p == U(2**self.width[a[0]] - 1)).astype(U),
                             "concat": lambda p, q: p << U(self.width[a[1]]) | q,
                             "ite": lambda c, p, q: np.where(c != U(0), p, q)}[op](*x)
                m[i] = r
            return m[i]

        start = 0
        for r in regs:
            start |= self.node[self.init[r]][1][0] << offset[r]
        visited = frontier = np.array([start], dtype=U)
        with np.errstate(over="ignore"):
            while len(frontier):
                found = []
                for lo in range(0, len(frontier), 4096):
                    s = frontier[lo:lo + 4096, None]
                    m = dict(env)
                    for r in regs:
                        m[r] = s >> U(offset[r]) & U(2**self.width[r] - 1)
                    t = U(0)
                    for r in regs:
                        t = t | ev(self.next[r], m) << U(offset[r])
                    found.append(np.unique(t))
                frontier = np.setdiff1d(np.unique(np.concatenate(found)), visited, assume_unique=True)
                visited = np.union1d(visited, frontier)
        return visited


class Unroll:
    """Frame 0 is `start` ({reg: term}, default: free). Later frames are functions of it."""
    def __init__(self, net, start=None):
        self.net = net
        self.frames = [{r: (start or {}).get(r, z3.BitVec(f"s{r}", net.width[r])) for r in net.regs}]
        self.ins = []

    def pairs(self, t):
        while len(self.ins) <= t:
            k = len(self.ins)
            self.ins.append({n: z3.BitVec(f"i{k}_{n}", self.net.width[i]) for n, i in self.net.inputs.items()})
        return ([(self.net.z(r), self.frame(t)[r]) for r in self.net.regs] +
                [(self.net.z(i), self.ins[t][n]) for n, i in self.net.inputs.items()])

    def frame(self, t):
        while len(self.frames) <= t:
            p = self.pairs(len(self.frames) - 1)
            self.frames.append({r: z3.substitute(self.net.z(self.net.next[r]), *p) for r in self.net.regs})
        return self.frames[t]

    def bads(self, t):
        """One term per assertion. All methods query them one at a time."""
        p = self.pairs(t)
        return [z3.substitute(self.net.z(b), *p) == 1 for b in self.net.bads]


def reset(net):
    return {r: net.z(i) for r, i in net.init.items()}


class Rejected(Exception):
    pass


class Unknown(Exception):
    pass


def sat(s, *extra):
    r = s.check(*extra)
    if r == z3.unknown:
        raise Unknown(s.reason_unknown())
    return r == z3.sat


class Lemma:
    """A constraint on control registers, as a list of conjuncts over the packed word."""
    def __init__(self, net, names):
        self.net, self.regs = net, [net.states[n] for n in names]
        self.width = sum(net.width[r] for r in self.regs)
        self.parts = []           # functions: packed control term -> Bool

    def word(self, frame):
        return z3.Concat(*(frame[r] for r in reversed(self.regs)))

    def on(self, frame):
        w = self.word(frame)
        return z3.And(*(p(w) for p in self.parts))

    def certify(self):
        """Reset satisfies the lemma and the FULL transition relation preserves it."""
        s = z3.SolverFor("QF_BV")
        if sat(s, z3.Not(self.on(Unroll(self.net, reset(self.net)).frame(0)))):
            raise Rejected("reset")
        u = Unroll(self.net)
        s.add(self.on(u.frame(0)), z3.Not(self.on(u.frame(1))))
        if sat(s):
            raise Rejected("not inductive")


def raw_lemma(net, names, states):
    lemma = Lemma(net, names)
    values = [int(v) for v in states]
    lemma.parts.append(lambda w: z3.Or(*(w == v for v in values)))
    return lemma


def shrink(states, value, width):
    """Drop literals from a full assignment while no listed state matches the cube."""
    import numpy as np
    U, mask = np.uint64, 2**width - 1
    diff = states ^ U(value)
    for i in reversed(range(width)):
        if ((diff & U(mask & ~(1 << i))) != 0).all():
            mask &= ~(1 << i)
    return mask, value & mask


def small_cubes(states, width):
    """Every cube of one or two literals that contains no listed state."""
    import numpy as np
    bits = (states[:, None] >> np.arange(width, dtype=np.uint64) & np.uint64(1)).astype(np.float64)
    lits = np.concatenate([1 - bits, bits], axis=1)          # literal j: bit j%width is j//width
    absent = lits.T @ lits == 0
    single = absent.diagonal()
    for i, j in zip(*np.nonzero(np.triu(absent))):
        i, j = int(i), int(j)
        if i == j or not (single[i] or single[j] or i % width == j % width):
            pair = {i % width: i // width, j % width: j // width}
            yield sum(1 << b for b in pair), sum(v << b for b, v in pair.items())


def cube_lemma(net, names, states, kmax=1):
    """Starts from all one- and two-literal cubes free of listed states. Then adds only the
    larger ones the solver runs into: first those that spoil the induction step for the
    property, then those that spoil inductiveness of the lemma itself."""
    lemma, u, s = Lemma(net, names), Unroll(net), z3.SolverFor("QF_BV")
    known, now, after = set(map(int, states)), lemma.word(u.frame(0)), lemma.word(u.frame(1))

    def add(mask, value):
        def clause(w):
            return z3.Or(*(z3.Extract(i, i, w) != (value >> i & 1) for i in range(lemma.width) if mask >> i & 1))
        lemma.parts.append(clause)
        s.add(clause(now))

    def block(model):
        value = model.eval(now, model_completion=True).as_long()
        if value not in known:
            add(*shrink(states, value, lemma.width))
        return value not in known

    for cube in small_cubes(states, lemma.width):
        add(*cube)
    k = 1
    while k <= kmax:
        # An activation literal keeps the property assumptions apart from the lemma.
        on = z3.Bool("assume_property")
        s.add(*(z3.Implies(on, z3.Not(b)) for b in u.bads(k - 1)))
        stuck = False
        for b in u.bads(k):
            while not stuck and sat(s, on, b):
                stuck = not block(s.model())      # a listed state: only a larger k can help
        if not stuck:
            break
        k += 1
    done = 0
    while done < len(lemma.parts):
        upto = len(lemma.parts)
        # Once unsatisfiable, a preservation check stays so when more clauses are added.
        while sat(s, z3.Not(z3.And(*(c(after) for c in lemma.parts[done:upto])))):
            if not block(s.model()):
                raise Rejected("a listed state steps outside the list")
        done = upto
    return lemma


def induction(net, lemma=None, kmax=20):
    """(k or None if kmax is reached). A base-case hit returns the violation instead."""
    base, b = z3.SolverFor("QF_BV"), Unroll(net, reset(net))
    step, u = z3.SolverFor("QF_BV"), Unroll(net)
    if lemma:
        step.add(lemma.on(u.frame(0)))    # certified inductive, so later frames follow
    for k in range(1, kmax + 1):
        for x in b.bads(k - 1):
            if sat(base, x):
                return "VIOLATION", k - 1
            base.add(z3.Not(x))
        step.add(*(z3.Not(x) for x in u.bads(k - 1)))
        if not any(sat(step, x) for x in u.bads(k)):
            return "PROVED", k
    return "UNDECIDED", kmax


def bmc(net, depth, lemma=None):
    """Checks cycles 0..depth. Returns None or a witness (free reset values, input rows)."""
    s, u = z3.SolverFor("QF_BV"), Unroll(net, reset(net))
    for t in range(depth + 1):
        if lemma:
            s.add(lemma.on(u.frame(t)))
        for x in u.bads(t):
            if sat(s, x):
                m = s.model()
                def val(e):
                    return m.eval(e, model_completion=True).as_long()
                return ({n: val(u.frames[0][r]) for n, r in net.states.items()},
                        [{n: val(e) for n, e in row.items()} for row in u.ins[:t + 1]])
            s.add(z3.Not(x))
    return None


def spacer(net, ms, bits):
    fp = z3.Fixedpoint()
    # Neither setting dominates. On arbiter the word-level one segfaults in z3 4.15.4.
    fp.set("xform.bit_blast", bits)
    fp.set(engine="spacer", timeout=ms)
    cur = [net.z(r) for r in net.regs]
    ins = [net.z(i) for i in net.inputs.values()]
    inv = z3.Function("inv", *(c.sort() for c in cur), z3.BoolSort())
    err = z3.Function("err", z3.BoolSort())
    fp.register_relation(inv, err)
    fp.declare_var(*cur, *ins)
    fp.rule(inv(*(reset(net).get(r, net.z(r)) for r in net.regs)))
    fp.rule(inv(*(net.z(net.next[r]) for r in net.regs)), inv(*cur))
    fp.rule(err(), z3.And(inv(*cur), z3.Or(*(net.z(b) == 1 for b in net.bads))))
    try:
        r = fp.query(err())
    except z3.Z3Exception:            # how the Python binding reports a timeout here
        return "UNDECIDED"
    return {"unsat": "PROVED", "sat": "VIOLATION"}.get(str(r), "UNDECIDED")


def abc_command(aig, seconds):
    return [ABC, "-c", f"read_aiger {aig}; strash; orpos; pdr -T {seconds}"]


def abc_pdr(aig, seconds):
    out = subprocess.run(abc_command(aig, seconds), capture_output=True, text=True, cwd=CACHE).stdout
    return ("PROVED" if "Property proved" in out else "VIOLATION" if "was asserted in frame" in out
            else "UNDECIDED"), out


def main():
    p = argparse.ArgumentParser()
    p.add_argument("task", choices=["prove", "bmc"])
    p.add_argument("design", choices=["fifo", "arbiter", "pipe", "credit"])
    p.add_argument("n", type=int)
    p.add_argument("w", type=int)
    p.add_argument("--method", choices=["plain", "raw", "cubes", "spacer", "spacer-bits", "pdr"], default="cubes")
    p.add_argument("--depth", type=int, default=12)
    p.add_argument("--kmax", type=int, default=20)
    p.add_argument("--bug", action="store_true")
    p.add_argument("--set", action="append", default=[], help="extra Verilog parameter, e.g. STALL=0")
    p.add_argument("--timeout-ms", type=int, default=20000)
    a = p.parse_args()
    params = {k: int(v) for k, v in (x.split("=") for x in a.set)}
    btor, aig = build(a.design, a.n, a.w, int(a.bug), **params)
    if a.method == "pdr":
        print(abc_pdr(aig, a.timeout_ms // 1000)[0])
        return
    z3.set_param("timeout", a.timeout_ms)
    net, info, lemma = Net(btor), "", None
    try:
        if a.method.startswith("spacer"):
            print(spacer(net, a.timeout_ms, a.method == "spacer-bits"))
            return
        if a.method in ("raw", "cubes"):
            t0 = time.perf_counter()
            names = control(a.design, a.n)
            states = net.explore(names)
            t1 = time.perf_counter()
            if a.method == "raw":
                lemma = raw_lemma(net, names, states)
            else:
                lemma = cube_lemma(net, names, states, kmax=a.kmax if a.task == "prove" else 1)
            t2 = time.perf_counter()
            lemma.certify()
            t3 = time.perf_counter()
            info = (f" states={len(states)} of=2^{lemma.width} clauses={len(lemma.parts)}"
                    f" explore_ms={(t1-t0)*1e3:.0f} derive_ms={(t2-t1)*1e3:.0f} certify_ms={(t3-t2)*1e3:.0f}")
        if a.task == "prove":
            verdict, k = induction(net, lemma, a.kmax)
            print(f"{verdict} k={k}{info}")
        else:
            w = bmc(net, a.depth, lemma)
            print((f"VIOLATION cycle={len(w[1]) - 1}" if w else f"BOUNDED_SAFE cycles=0..{a.depth}") + info)
    except Rejected as e:
        print(f"LEMMA_REJECTED {e}{info}")
        sys.exit(1)
    except Unknown as e:
        print(f"UNDECIDED {e}{info}")
        sys.exit(2)


if __name__ == "__main__":
    main()
