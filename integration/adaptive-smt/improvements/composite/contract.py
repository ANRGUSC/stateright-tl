"""The facts used by compose.py, proved for all 64-bit indexes. Nothing is assumed about other followers:
their only influence is that last and committed grow, with committed <= last <= 2^64-2."""
import z3

from compose import COMMITTED, LAST
from lia import translate
from model import components
from smt import MAX, Query, enumerate_all, value

DEPTH = 5  # longest violation of the contract that is searched for


class Follower:
    def __init__(self, mutant):
        self.peer = components(mutant)[0]
        self.p, self.variants = self.peer.fresh("p")  # variants: state is one of the three
        self.env = {k: z3.BitVec(k, 64) for k in ("last", "committed")}
        self.a = [z3.BitVec("kind", 8), z3.BitVec("x", 64), z3.BitVec("y", 64)]
        self.names = [*self.p.values(), *self.env.values(), *self.a]
        self.new, self.done, self.guard = self.peer.call("step", self.p, [*self.a, *self.env.values()])
        self.start, self.init_ok = self.peer.call("init", None, [self.env["last"], self.p["have"]])[1:]

    def query(self):
        q = Query()
        for v in self.names:
            q.fresh(v.decl().name(), v.sort())
        q.add(translate(self.variants))
        return q

    def inv(self, p, env=None):
        last, committed = (env or self.env).values()
        _, ok, defined = self.peer.call("inv", p, [last, committed])
        return z3.And(ok, defined, z3.ULE(committed, last), z3.ULE(last, MAX))

    def cls(self, p):
        return [*(p[f"p.{k}"] for k in ("state", "paused", "ins.count", "recent_active")),
                z3.UGE(p["p.matched"], self.env["committed"])]

    def classes(self, given, *terms):
        q = self.query()
        q.add(translate(given))
        return [(row[:4], row[4], *row[5:]) for row in enumerate_all(q, [translate(t) for t in terms])]


def follower(mutant):
    """((initial classes, all classes, class edges), None), (None, trace) or (None, None)."""
    f = Follower(mutant)
    p, new = f.p, f.new
    initially = z3.And(f.env["committed"] == 0, z3.ULE(f.env["last"], MAX), z3.ULE(p["have"], f.env["last"]))
    grown = {k: z3.BitVec(k + "'", 64) for k in f.env}
    grows = z3.And([z3.UGE(grown[k], f.env[k]) for k in grown])
    moved = z3.UGE(new["p.matched"], p["p.matched"])
    q = f.query()
    for k, v in grown.items():
        q.fresh(k + "'", v.sort())
    in_range = z3.And(z3.ULE(grown["committed"], grown["last"]), z3.ULE(grown["last"], MAX))
    proof = {
        "init": z3.And(initially, z3.Not(z3.And(f.init_ok, f.inv(f.start)))),
        "step": z3.And(f.inv(p), z3.Or(z3.Not(f.guard), z3.And(f.done != 0, z3.Not(z3.And(f.inv(new), moved))))),
        "stable": z3.And(f.inv(p), grows, in_range, z3.Not(f.inv(p, grown))),
    }
    if any(q.refute(translate(bad)) is not None for bad in proof.values()):
        return None, violation(f)
    init = f.classes(initially, *f.cls(f.start))
    states = f.classes(f.inv(p), *f.cls(p))
    rows = f.classes(z3.And(f.inv(p), f.done != 0), *f.cls(p), f.done == 2, *f.cls(new))
    return (set(init), set(states), {(row[:2], row[2], (row[3:7], row[7])) for row in rows}), None


def violation(f):
    """A shortest violation of a follower property when last and committed may grow at any time."""
    q, good = Query(), f.peer.call("safe", f.new, [f.env["last"]])
    bad = z3.Or(z3.Not(f.guard), z3.And(f.done != 0, z3.Not(z3.And(*good[1:], z3.UGE(f.new["p.matched"], f.p["p.matched"])))))
    bad, step = translate(bad), {k: translate(v) for k, v in f.new.items()}
    old = [translate(v) for v in f.names]

    def frame(i):
        return {v.decl().name(): q.fresh(f"{v.decl().name()}@{i}", v.sort()) for v in f.names}

    def at(term, s):
        return z3.substitute(term, *zip(old, s.values()))
    s = frame(0)
    last, committed = s["last"], s["committed"]
    q.add(committed == 0, last <= MAX, s["p.have"] <= last)
    q.add(*(s["p."+k] == at(translate(v), s) for k, v in f.start.items()))
    trace = [(z3.IntVal(0), last, s["p.have"])]
    for i in range(DEPTH):
        m = q.refute(at(bad, s))
        if isinstance(m, str):
            return None
        if m is not None:
            return [tuple(value(m, v) for v in e) for e in [*trace, (s["kind"], s["x"], s["y"])]]
        t, env = frame(i+1), q.fresh(f"env@{i}", z3.BoolSort())
        trace.append((z3.If(env, z3.If(t["last"] > s["last"], LAST, COMMITTED), s["kind"]),
                      z3.If(env, z3.If(t["last"] > s["last"], t["last"], t["committed"]), s["x"]), z3.If(env, 0, s["y"])))
        q.add(z3.If(env, z3.And(t["last"] >= s["last"], t["committed"] >= s["committed"],
                                z3.Or(t["last"] == s["last"], t["committed"] == s["committed"]),
                                *(t["p."+k] == s["p."+k] for k in step)),
                    z3.And(at(translate(f.done), s) != 0, t["last"] == s["last"], t["committed"] == s["committed"],
                           *(t["p."+k] == at(v, s) for k, v in step.items()))),
              t["committed"] <= t["last"], t["last"] <= MAX)
        s = t
    return None


def commit_lemma(f, mutant):
    """None if maybe_commit moves committed only forward, up to last, and to an index matched by a
    majority, for any matched indexes up to last. Otherwise (last, matched), or an UNKNOWN verdict."""
    leader, q = components(mutant)[1], Query()
    s = {"voters": f + 1, "last": z3.BitVec("last", 64), "committed": z3.BitVec("committed", 64)}
    m = [z3.BitVec(f"m{i}", 64) for i in range(f)]
    for v in [s["last"], s["committed"], *m]:
        q.fresh(v.decl().name(), v.sort())
    q.add(translate(z3.And(*(z3.ULE(v, s["last"]) for v in [s["committed"], *m]), z3.ULE(s["last"], MAX))))
    args = m + [0] * (4 - f)
    new, _, ok = leader.call("maybe_commit", s, args)
    _, majority, counted = leader.call("quorum", new, args)
    good = z3.Or(new["committed"] == s["committed"], z3.And(
        z3.UGT(new["committed"], s["committed"]), z3.ULE(new["committed"], s["last"]), majority))
    bad = translate(z3.Not(z3.And(ok, counted, good)))
    out = q.refute(bad)
    if out is None or isinstance(out, str):
        return out
    replayable = q.refute(z3.And(bad, z3.Int("last") < MAX))  # room for the append that triggers the rule
    out = replayable if isinstance(replayable, z3.ModelRef) else out
    return value(out, z3.Int("last")), [value(out, z3.Int(f"m{i}")) for i in range(f)]
