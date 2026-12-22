"""Z3 on the whole cluster, one verdict line on stdout. All 64-bit indexes up to 2^64-2.

    smt.py bmc F D        monolithic, every sequence of at most D events
    smt.py kind F K       monolithic k-induction on the properties alone, k = 1..K
    smt.py inv F          monolithic 1-induction with Peer::inv for every follower
    smt.py ctl-bmc F D    control explicit, indexes symbolic: BMC over control vectors
    smt.py ctl-inv F      control explicit, indexes symbolic: one induction query per control vector
Options: --mutant=NAME, --bv to bit-blast instead of using integers (monolithic modes only), and
--cover=GOAL for bmc (snapshot, replicate, commit).

PASS bounded, PASS unbounded, FAIL trace (replayed natively), or UNKNOWN reason.
"""
import sys
import time

import z3

from lia import translate
from model import components, confirm

LIMIT_MS = 30000
MAX = 2**64 - 2
APPEND = 8
DATA = ("p.matched", "p.next_idx", "p.pending_snapshot", "have")


class Query:
    """A solver that adds the range of every integer it declares."""
    count, seconds = 0, 0.0

    def __init__(self, bv=False):
        self.bv, self.sol = bv, z3.SolverFor("QF_BV") if bv else z3.SimpleSolver()
        self.sol.set(timeout=LIMIT_MS)
        self.add = self.sol.add

    def fresh(self, name, sort):
        """A copy of a bit-vector or Boolean constant."""
        if self.bv or sort == z3.BoolSort():
            return z3.Const(name, sort)
        v = z3.Int(name)
        self.add(v >= 0, v < 1 << sort.size())
        return v

    def refute(self, bad):
        """None if bad is impossible, a model if it is possible, or why the solver gave up."""
        self.sol.push()
        self.sol.add(bad)
        start = time.perf_counter()
        r = self.sol.check()
        Query.count, Query.seconds = Query.count + 1, Query.seconds + time.perf_counter() - start
        out = None if r == z3.unsat else self.sol.model() if r == z3.sat else "UNKNOWN " + self.sol.reason_unknown()
        self.sol.pop()
        return out


def value(m, t):
    v = m.eval(t, model_completion=True)
    return z3.is_true(v) if z3.is_bool(v) else v.as_long()


class Cluster:
    """Transition relation over a flat state {"last", "committed", "0.p.matched", ...}. It is
    built from the lowered bit-vector terms and then translated once, unless bv is set."""

    def __init__(self, followers, mutant="none", bv=False):
        self.f, self.bv = followers, bv
        self.peer, self.leader = components(mutant)
        self.fields = list(self.peer.scalars())
        s = {"last": z3.BitVec("last", 64), "committed": z3.BitVec("committed", 64)}
        domain = [z3.ULE(s["last"], MAX)]
        for i in range(followers):
            state, ok = self.peer.fresh(str(i))
            s |= {f"{i}.{k}": v for k, v in state.items()}
            domain.append(ok)
        a = [z3.BitVec("who", 8), z3.BitVec("kind", 8), z3.BitVec("x", 64), z3.BitVec("y", 64)]
        self.sorts = {k: v.sort() for k, v in s.items()}
        self.inputs = [(v.decl().name(), v.sort()) for v in a]
        new, enabled, panics = self.step(s, a)
        snapshot = [new[f"{i}.p.state"] == 2 for i in range(self.f)]
        replicate = [new[f"{i}.p.state"] == 1 for i in range(self.f)]
        monotone = [z3.UGE(new[k], s[k]) for k in s if k == "committed" or k.endswith("matched")]
        code = (lambda x: x) if bv else translate
        self.s, self.new = ({k: code(v) for k, v in d.items()} for d in (s, new))
        self.a, self.enabled, self.panics = [code(v) for v in a], code(enabled), code(panics)
        self.domain, self.init, self.safe, self.inv = map(code, (z3.And(domain), self.start(s), self.holds(s), self.strong(s)))
        self.violated = code(z3.Or(panics, z3.And(enabled, z3.Not(z3.And(self.holds(new), *monotone)))))
        self.broken = code(z3.Or(panics, z3.And(enabled, z3.Not(z3.And(self.strong(new), *monotone)))))
        self.goals = {k: code(z3.And(enabled, z3.Not(panics), g)) for k, g in {
            "snapshot": z3.Or(snapshot), "replicate": z3.Or(replicate), "commit": z3.UGE(new["committed"], 1 << 40)}.items()}

    def get(self, s, i):
        return {k: s[f"{i}.{k}"] for k in self.fields}

    def lead(self, method, s, args):
        return self.leader.call(method, {"voters": self.f + 1, "last": s["last"], "committed": s["committed"]}, args)

    def holds(self, s):
        """Every property, and no panic while evaluating it."""
        out, snapshots = [], z3.BitVecVal(0, 8)
        for i in range(self.f):
            out += self.peer.call("safe", self.get(s, i), [s["last"]])[1:]
            snapshots += z3.If(self.peer.call("in_snapshot", self.get(s, i))[1], z3.BitVecVal(1, 8), z3.BitVecVal(0, 8))
        return z3.And(*out, *self.lead("quorum", s, self.matched(s))[1:], *self.lead("unblocked", s, [snapshots])[1:])

    def strong(self, s):
        return z3.And(z3.ULE(s["last"], MAX), self.holds(s), *(
            t for i in range(self.f) for t in self.peer.call("inv", self.get(s, i), [s["last"], s["committed"]])[1:]))

    def matched(self, s):
        return [s[f"{i}.p.matched"] if i < self.f else 0 for i in range(4)]

    def start(self, s):
        out = [z3.ULE(s["last"], MAX), s["committed"] == 0]
        for i in range(self.f):
            _, p, defined = self.peer.call("init", None, [s["last"], s[f"{i}.have"]])
            out += [z3.ULE(s[f"{i}.have"], s["last"]), defined, *(s[f"{i}.{k}"] == p[k] for k in p)]
        return z3.And(out)

    def step(self, s, a):
        """(new state, enabled, panics), mirroring Cluster::step in main.rs."""
        who, kind, x, y = a
        mover = self.get(s, self.f-1)
        for i in range(self.f-1):
            mover = {k: z3.If(who == i, s[f"{i}.{k}"], v) for k, v in mover.items()}
        new, done, guard = self.peer.call("step", mover, [kind, x, y, s["last"], s["committed"]])
        own = who == self.f
        t = {f"{i}.{k}": z3.If(who == i, new[k], s[f"{i}.{k}"]) for i in range(self.f) for k in self.fields}
        grown, ok, _ = self.lead("append", s, [x])
        t = {"last": z3.If(own, grown["last"], s["last"]), "committed": s["committed"]} | t
        lead, _, defined = self.lead("maybe_commit", t, self.matched(t))
        t["committed"] = z3.If(z3.Or(own, done == 2), lead["committed"], s["committed"])
        enabled = z3.And(z3.ULE(who, self.f), z3.If(own, z3.And(kind == APPEND, ok, z3.ULE(x, MAX), y == 0), done != 0))
        return t, enabled, z3.Or(z3.And(z3.ULT(who, self.f), z3.Not(guard)), z3.Not(defined))

    def at(self, f, s, a=None):
        return z3.substitute(f, *((self.s[k], s[k]) for k in s), *zip(self.a, a or self.a))

    def frame(self, q, i):
        return ({k: q.fresh(f"{k}@{i}", v) for k, v in self.sorts.items()},
                [q.fresh(f"{k}@{i}", v) for k, v in self.inputs])

    def trace(self, m, s, actions):
        return " ".join([str(value(m, s["last"])), *(str(value(m, s[f"{i}.have"])) for i in range(self.f)),
                         *(",".join(str(value(m, v)) for v in a) for a in actions)])


def bmc(c, depth, cover=None):
    """(verdict, trace). There is a trace only if a violation, or the goal, was found."""
    q = Query(c.bv)
    first, a = c.frame(q, 0)
    s, actions = first, []
    q.add(c.at(c.init, s))
    m = q.refute(z3.Not(c.at(c.safe, s)))
    for i in range(depth):
        if m is None:
            actions.append(a)
            m = q.refute(c.at(c.goals[cover] if cover else c.violated, s, a))
        if m is not None:
            break
        t, b = c.frame(q, i+1)
        # Without a violation the step cannot panic, so new is meaningful.
        q.add(c.at(c.enabled, s, a), z3.Not(c.at(c.panics, s, a)), *(t[k] == c.at(c.new[k], s, a) for k in t))
        s, a = t, b
    if isinstance(m, str):
        return m, None
    return (f"PASS bounded depth={depth}", None) if m is None else ("FAIL", c.trace(m, first, actions))


def induction(c, k, holds, broken):
    """Any k steps from states satisfying holds end well, and so do the first k-1 from init."""
    base, trace = bmc(c, k-1)
    if not base.startswith("PASS"):
        return base, trace
    q = Query(c.bv)
    s, a = c.frame(q, 0)
    if q.refute(z3.And(c.at(c.init, s), z3.Not(c.at(holds, s)))) is not None:
        return "UNKNOWN the invariant does not hold initially", None
    q.add(c.at(c.domain, s), c.at(holds, s))
    for i in range(1, k):
        t, b = c.frame(q, i)
        q.add(c.at(c.enabled, s, a), z3.Not(c.at(c.panics, s, a)), *(t[n] == c.at(c.new[n], s, a) for n in t))
        q.add(c.at(holds, t))
        s, a = t, b
    m = q.refute(c.at(broken, s, a))
    return f"PASS unbounded k={k}" if m is None else m if isinstance(m, str) else f"UNKNOWN not {k}-inductive", None


class Control:
    """Everything but four indexes per follower is explicit. A control vector is a sorted tuple of
    follower controls, so permuted followers are merged."""

    def __init__(self, c):
        self.c, self.cache = c, {}
        self.keys = [k for k in c.fields if k not in DATA]
        p = c.peer.call("init", None, [0, 0])[1]
        self.start = (tuple(value(EMPTY, p[k]) for k in self.keys),) * c.f
        self.edges, todo = {}, [self.start[0]]
        while todo:
            u = todo.pop()
            if u not in self.edges:
                self.edges[u] = self.successors(u)
                todo += self.edges[u]

    def successors(self, u):
        """All next controls of one follower over any indexes. Complete, because it ends with unsat."""
        q, sorts = Query(), self.c.sorts
        names = {**{k: sorts["0."+k] for k in DATA}, **{k: sorts["last"] for k in ("x", "y", "last", "committed")},
                 "kind": z3.BitVecSort(8)}
        v = {k: z3.Const(k, sort) for k, sort in names.items()}
        for k, sort in names.items():
            q.fresh(k, sort)
        new, done, guard = self.c.peer.call("step", {k: v[k] for k in DATA} | dict(zip(self.keys, u)),
                                            [v[k] for k in ("kind", "x", "y", "last", "committed")])
        q.add(translate(z3.And(done != 0, guard)))
        return enumerate_all(q, [translate(new[k]) for k in self.keys])

    def fix(self, f, vector, who=None):
        """f with the control, and the moving follower if given, substituted and simplified away."""
        key = f.get_id(), vector, who
        if key not in self.cache:
            pairs = [(self.c.s[f"{i}.{k}"], literal(v)) for i, u in enumerate(vector) for k, v in zip(self.keys, u)]
            pairs += [] if who is None else [(self.c.a[0], z3.IntVal(who))]
            self.cache[key] = z3.simplify(z3.substitute(f, *pairs))
        return self.cache[key]

    def relation(self, vector, who, target, order):
        """The relation of one control edge, over the indexes before, the inputs and primed indexes after."""
        key = vector, who, target
        if key not in self.cache:
            c = self.c

            def new(k):
                return self.fix(c.new[k], vector, who)
            eq = [z3.Int(k + "'") == new(k) for k in ("last", "committed")]
            eq += [z3.Int(f"{j}.{k}'") == new(f"{i}.{k}") for j, i in enumerate(order) for k in DATA]
            if who < c.f:
                eq += [new(f"{who}.{k}") == literal(w) for k, w in zip(self.keys, target[order.index(who)])]
            self.cache[key] = z3.And(c.a[0] == who, self.fix(c.enabled, vector, who),
                                     z3.Not(self.fix(c.panics, vector, who)), *eq)
        return self.cache[key]

    def moves(self, vector):
        """(who, next vector, order), where order[j] is the old position of the new follower j."""
        f = self.c.f
        yield f, vector, tuple(range(f))
        for i, u in enumerate(vector):
            if i == 0 or vector[i-1] != u:
                for t in self.edges[u]:
                    raw = vector[:i] + (t,) + vector[i+1:]
                    order = tuple(sorted(range(f), key=lambda j: raw[j]))
                    yield i, tuple(raw[j] for j in order), order


EMPTY = z3.Solver()
EMPTY.check()
EMPTY = EMPTY.model()


def literal(v):
    return z3.BoolVal(v) if isinstance(v, bool) else z3.IntVal(v)


def enumerate_all(q, terms):
    """Every value of terms that the query allows."""
    out = []
    while (m := q.refute(True)) is not None:
        if isinstance(m, str):
            raise RuntimeError(m)
        out.append(tuple(value(m, t) for t in terms))
        q.add(z3.Or([t != literal(v) for t, v in zip(terms, out[-1])]))
    return out


def control_induction(ctl):
    c, q = ctl.c, Query()
    s, _ = c.frame(q, "init")
    if q.refute(z3.And(c.at(c.init, s), z3.Not(c.at(c.inv, s)))) is not None:
        return "UNKNOWN the invariant does not hold initially", None
    data = {k: v for k, v in c.sorts.items() if not k[2:] in ctl.keys}
    todo, seen = [ctl.start], set()
    while todo:
        v = todo.pop()
        if v in seen:
            continue
        seen.add(v)
        todo += [t for _, t, _ in ctl.moves(v)]
        q = Query()
        for k, sort in [*data.items(), *c.inputs]:
            q.fresh(k, sort)
        q.add(ctl.fix(c.inv, v))
        m = q.refute(ctl.fix(c.broken, v))
        if m is not None:
            return m if isinstance(m, str) else "UNKNOWN not inductive at a control vector", None
    return f"PASS unbounded control_vectors={len(seen)} follower_controls={len(ctl.edges)}", None


def control_bmc(ctl, depth):
    """A node is a control vector at a depth with its own indexes and an activation literal, which
    implies that some edge from an active node of the previous layer was taken."""
    c, q = ctl.c, Query()
    data = {k: v for k, v in c.sorts.items() if not k[2:] in ctl.keys}

    def node(d, n, v):
        return v, z3.Bool(f"on@{d}.{n}"), {k: q.fresh(f"{k}@{d}.{n}", s) for k, s in data.items()}

    def at(f, nd, a=None):
        return c.at(ctl.fix(f, nd[0]), nd[2], a)
    first = node(0, 0, ctl.start)
    q.add(first[1], at(c.init, first))
    layer, actions, back = [first], [], {}
    for d in range(depth):
        a = [q.fresh(f"{k}@{d}", s) for k, s in c.inputs]
        actions.append(a)
        bad = [z3.And(nd[1], at(c.violated, nd, a)) for nd in layer]
        m = q.refute(z3.Or(bad))
        if isinstance(m, str):
            return m, None
        if m is not None:
            return "FAIL", control_trace(c, m, next(n for n, b in zip(layer, bad) if value(m, b)), actions, back)
        nxt = {}
        for nd in layer if d < depth-1 else ():
            for who, v, order in ctl.moves(nd[0]):
                if v not in nxt:
                    nxt[v] = node(d+1, len(nxt), v)
                t = nxt[v]
                rel = c.at(ctl.relation(nd[0], who, v, order), nd[2], a)
                rel = z3.substitute(rel, *((z3.Int(k + "'"), t[2][k]) for k in data))
                back.setdefault(t[1], []).append((z3.And(nd[1], rel), nd, order))
        layer = list(nxt.values())
        q.add(*(z3.Implies(on, z3.Or([e[0] for e in back[on]])) for _, on, _ in layer))
    return f"PASS bounded depth={depth}", None


def control_trace(c, m, nd, actions, back):
    """The events along the active path, with the sorting of the followers undone."""
    orders = [tuple(range(c.f))]
    while nd[1] in back:
        _, nd, order = next(e for e in back[nd[1]] if value(m, e[0]))
        orders.insert(0, order)
    names, moved = list(range(c.f)), []  # names[j]: concrete follower at the sorted position j
    for a, order in zip(actions, orders, strict=True):
        who = value(m, a[0])
        moved.append([z3.IntVal(names[who] if who < c.f else who), *a[1:]])
        names = [names[j] for j in order]
    return c.trace(m, nd[2], moved)


def main(mode, *rest):
    rest = [str(r) for r in rest]
    option = dict(r[2:].partition("=")[::2] for r in rest if r.startswith("--"))
    f, *n = [int(r) for r in rest if not r.startswith("--")]
    mutant, cover = option.get("mutant", "none"), option.get("cover")
    c = Cluster(f, mutant, "bv" in option)
    if mode == "bmc":
        out, trace = bmc(c, n[0], cover)
        if cover:
            return f"COVER {trace}" if trace else out
    elif mode == "kind":
        for k in range(1, n[0]+1):
            out, trace = induction(c, k, c.safe, c.violated)
            if "inductive" not in out:
                break
    elif mode == "inv":
        out, trace = induction(c, 1, c.inv, c.broken)
    else:
        out, trace = {"ctl-bmc": control_bmc, "ctl-inv": control_induction}[mode](Control(c), *n)
    return confirm(mutant, f, trace) if trace else out


if __name__ == "__main__":
    print(main(*sys.argv[1:]), f"queries={Query.count} solver_ms={Query.seconds*1e3:.0f}")
