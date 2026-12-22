"""Depth-free transition systems for the existing models.

A System holds expressions over one copy of its state variables and inputs:
init(s), legal(s, i), next(s, i) and fail(s, i). `fail` is the negated property
plus any arithmetic overflow, so overflow is always an obligation and never an
assumption. The claim to prove is: no reachable s and legal i satisfy fail.
"""
import subprocess

import z3

import build as b
from lower import Lower, methods

SMALL = ("ack", "allocation", "queue", "monitor", "lock")
EXTRACTED = ("raft", "reno", "reno-raw", "reno-config")
FULL = 2**64 - 1
# Harness starting points, identical to extraction/native.rs.
RAFT0 = dict(matched=3, next_idx=5, paused=1)
RENO0 = dict(cwnd=2048, mss=1024, ssthresh=FULL, rwnd=65536, in_fast_recovery=0, in_rto_recovery=0)


def lit(v, x):
    return z3.BoolVal(bool(x)) if z3.is_bool(v) else z3.BitVecVal(x, v.sort())


def wide(x, extra=2):
    return z3.ZeroExt(extra, x)


def popcount(mask, width):
    return z3.Sum(*(z3.ZeroExt(width - 1, z3.Extract(i, i, mask)) for i in range(mask.size())))


class System:
    """param is N for the finite models and the largest input for raft/reno."""

    def __init__(self, name, param, mutant=False):
        self.name, self.param, self.mutant = name, param, mutant
        self.ctl = None         # index of an explicitly enumerated control variable
        self.phases = [None]
        self.covers = {}        # events that must be reachable, else the claim is vacuous
        self.init_atoms = []    # extra (text, expr) facts of a symbolic initial state
        self.split = [[]]       # exhaustive list of input substitutions
        getattr(self, "_" + ("small" if name in SMALL else name.split("-")[0]))()

    def _const_init(self, values):
        self.init = z3.And(*(v == lit(v, x) for v, x in zip(self.vars, values)))

    # ack, allocation, queue, monitor, lock: relations emitted by engine/main.rs
    def _small(self):
        text = subprocess.check_output(self.native("emit"), text=True)
        phase, x, y, z, i, op = z3.BitVecs("phase x y z i op", 32)
        p = {k: z3.BitVec(k, 32) for k in "XYZ"} | dict(x=x, y=y, z=z, i=i, bad=z3.BitVec("bad", 32))
        self.vars, self.inputs = [phase, x, y, z], [op, i]
        self._const_init([0] * 4)
        legal, bad, nxt, self.edges = [], {}, [phase, x, y, z], {}
        for block in text.split("EDGE ")[1:]:
            header, body = block.split("\n", 1)
            pre, o, post, self.choices = map(int, header.split())
            [rel] = z3.parse_smt2_string(body, decls=p)
            on = z3.And(phase == pre, op == o)
            legal.append(z3.And(on, z3.ULT(i, self.choices)))
            terms = [rel.arg(j).arg(1) for j in range(4)]
            nxt = [z3.If(on, t, e) for t, e in zip([z3.BitVecVal(post, 32), *terms[:3]], nxt)]
            bad[pre] = z3.And(phase == pre, terms[3] != 0)
            self.edges[pre, o] = post
        self.legal, self.next, self.fail = z3.Or(*legal), nxt, z3.Or(*bad.values())
        self.ctl, self.phases = 0, sorted(bad)
        self.covers = {
            "ack": {"non-empty certificate": z3.And(phase == 1, y != 0)},
            "allocation": {"both owners hold something": z3.And(x != 0, y != 0)},
            "queue": {"non-zero head": x & 3 == 3},
            "monitor": {"marked non-zero head checked": z3.And(phase == 1, y == 3)},
            "lock": {"held": z3.And(phase == 1, x != 0)}}[self.name]

    def _raft(self):
        self.vars = [z3.BitVec("matched", 64), z3.BitVec("next_idx", 64), z3.Bool("paused")]
        n = z3.BitVec("n", 64)
        self.inputs, self.legal = [n], z3.ULE(n, z3.BitVecVal(self.param, 64))
        self._const_init(RAFT0.values())
        old = dict(zip(RAFT0, self.vars))
        lower = Lower(methods(b.METHODS.parent, "raft"), old)
        advanced = lower.call("maybe_update", n)
        new = lower.state
        if self.mutant:
            new["paused"] = z3.Or(advanced, new["paused"])
        self.next = [new[k] for k in RAFT0]
        # Same postconditions as native.rs, but n+1 is taken in 66 bits.
        up = wide(n) + 1
        prev = wide(old["next_idx"])
        bad = z3.Or(new["matched"] != z3.If(z3.UGT(n, old["matched"]), n, old["matched"]),
                    wide(new["next_idx"]) != z3.If(z3.UGT(up, prev), up, prev),
                    advanced != (new["matched"] != old["matched"]),
                    new["paused"] != z3.And(old["paused"], z3.Not(advanced)))
        self.overflow = z3.Not(z3.And(*lower.guards))
        self.bad = bad
        self.fail = z3.And(self.legal, z3.Or(self.overflow, bad))
        self.covers = {"advances": z3.And(self.legal, advanced),
                       "stale acknowledgment": z3.And(self.legal, z3.Not(advanced), z3.Not(old["paused"]))}

    def _reno(self):
        self.vars = [z3.Bool(k) if k.startswith("in_") else z3.BitVec(k, 64) for k in RENO0]
        old = dict(zip(RENO0, self.vars))
        top = z3.BitVecVal(self.param if self.name != "reno-config" else FULL, 64)
        harness = z3.BoolVal(False)
        if self.name == "reno":     # native.rs input: low bit is the event, the rest is KiB in flight
            a = z3.BitVec("a", 64)
            timeout, segments = z3.Extract(0, 0, a) == 1, z3.LShR(a, 1)
            flight, harness = segments * 1024, z3.UGE(segments, 2**54)
            self.inputs, self.legal = [a], z3.ULE(a, top)
        else:                       # the event, and any u64 number of bytes
            timeout, flight = z3.Bool("timeout"), z3.BitVec("flight", 64)
            self.inputs, self.legal = [timeout, flight], z3.ULE(flight, top)
        if self.name == "reno-config":  # any mss up to param and any receive window
            mss = old["mss"]
            self._const_init(RENO0.values())
            self.init_atoms = [("mss <= param", z3.ULE(mss, z3.BitVecVal(self.param, 64)))]
            self.init = z3.And(self.init_atoms[0][1], *(
                old[k] == lit(old[k], v) for k, v in RENO0.items() if k not in ("mss", "rwnd")))
        else:
            self._const_init(RENO0.values())
        fns = methods(b.METHODS.parent, "reno")
        loss, rto = Lower(fns, old), Lower(fns, old)
        loss.call("on_loss", None, flight)
        rto.call("on_rto", None, flight)
        new = {k: z3.If(timeout, rto.state[k], loss.state[k]) for k in old}
        if self.mutant:
            new["ssthresh"] = z3.If(z3.And(timeout, old["in_rto_recovery"]), z3.BitVecVal(0, 64), new["ssthresh"])
        self.next = [new[k] for k in RENO0]
        fast, slow = old["in_fast_recovery"], old["in_rto_recovery"]
        # The config variant drops nothing: 2*mss is compared in 66 bits.
        bad = z3.Or(
            z3.ULT(wide(new["ssthresh"]), 2 * wide(new["mss"])), z3.ULT(new["cwnd"], new["mss"]),
            z3.If(timeout,
                  z3.Or(new["cwnd"] != new["mss"], z3.Not(new["in_rto_recovery"]), new["in_fast_recovery"],
                        z3.And(slow, new["ssthresh"] != old["ssthresh"])),
                  z3.Or(z3.Not(new["in_fast_recovery"]),
                        z3.And(fast, z3.Or(*(new[k] != old[k] for k in old))))))
        self.overflow = z3.Or(harness, z3.Not(z3.If(timeout, z3.And(*rto.guards), z3.And(*loss.guards))))
        self.bad = bad
        self.fail = z3.And(self.legal, z3.Or(self.overflow, bad))
        self.covers = {
            "first loss": z3.And(self.legal, z3.Not(timeout), z3.Not(fast)),
            "repeated loss": z3.And(self.legal, z3.Not(timeout), fast),
            "repeated timeout": z3.And(self.legal, timeout, slow),
            "threshold set by flight": z3.And(self.legal, slow, z3.UGT(old["ssthresh"], 2 * old["mss"]))}
        if self.name == "reno" and self.param < 6:
            del self.covers["threshold set by flight"]

    def _malachite(self):
        """The oracle is first-vote state, not history: one mask per value.

        firstV |= bit iff the validator is in neither mask. So bit i of firstV
        is set exactly when i's first delivery carried V, which is what the
        history predicate in scale_smt.py computes. It reads no tally variable.
        """
        n, w = self.param, self.param.bit_length()
        seen, fa, fb = z3.BitVecs("seen firstA firstB", n)
        ca, cb = z3.BitVecs("countA countB", w)
        self.vars = [seen, ca, cb, fa, fb]
        addr, value = z3.BitVec("addr", w), z3.Bool("valueB")
        self.inputs, self.legal = [addr, value], z3.ULT(addr, n)
        self.split = [[(addr, z3.BitVecVal(i, w)), (value, z3.BoolVal(v))]
                      for i in range(n) for v in (False, True)]
        self._const_init([0] * 5)
        required = 2 * n // 3 + 1
        threshold = n // 3 + 1 if self.mutant else required
        bit = z3.BitVecVal(1, n) << z3.ZeroExt(n - w, addr)
        fresh, first = seen & bit == 0, (fa | fb) & bit == 0
        self.next = [seen | bit]
        for c, on in ((ca, z3.Not(value)), (cb, value)):
            self.next.append(c + z3.If(z3.And(fresh, on), z3.BitVecVal(1, w), z3.BitVecVal(0, w)))
        for f, on in ((fa, z3.Not(value)), (fb, value)):
            self.next.append(z3.If(z3.And(first, on), f | bit, f))
        # Rust counts in u64. The narrow counter must therefore never wrap.
        wrap = z3.And(self.legal, fresh, z3.If(value, cb, ca) == 2**w - 1)
        self.fail = z3.Or(wrap, *(z3.And(z3.UGE(c, threshold), z3.ULT(popcount(f, w), required))
                                  for c, f in ((ca, fa), (cb, fb))))
        self.covers = {"quorum": z3.UGE(ca, threshold),
                       "conflicting repeat vote": z3.And(self.legal, value, fa & bit != 0)}

    # Native side
    def native(self, mode, *args):
        if self.name == "malachite":
            exe = b.TALLY
        else:
            exe = b.ENGINE if self.name in SMALL else b.SLICES
        size = self.param + 1 if self.name in EXTRACTED else self.param
        return list(map(str, (exe, mode, self.name, size, 1, int(self.mutant), *args)))

    def action(self, values):
        """Rust action number of concrete input values."""
        if self.name in SMALL:
            return values[0] * self.choices + values[1]
        if self.name == "malachite":
            return 2 * values[0] + values[1]
        return values[0]

    def input_values(self, action):
        if self.name in SMALL:
            return list(divmod(action, self.choices))
        return list(divmod(action, 2)) if self.name == "malachite" else [action]

    def lines(self, text):
        """[(action or None, fields, bad)] from the shared native row format."""
        out = []
        for line in text.splitlines():
            act, fields = line.split("|")
            *fields, bad = map(int, fields.split())
            out.append((int(act) if act.strip() else None, fields, bool(bad)))
        return out

    def samples(self, walks=150, length=24):
        """Reachable native states. Raft/reno domains above 2^12 use a subset."""
        if self.name in EXTRACTED:
            raw = self.name != "reno" and self.name != "raft"
            size = min(self.param, 4095) if not raw else 4095
            s = System("reno" if raw else self.name, size, self.mutant)
            return s.lines(subprocess.check_output(s.native("sample", walks, 6), text=True))
        return self.lines(subprocess.check_output(self.native("sample", walks, length), text=True))


def exact(name, rows, checked):
    """One native call per row from an arbitrary u64 state. None means panic."""
    exe = b.EXACT_CHECKED if checked else b.EXACT
    text = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    out = subprocess.run([exe, name], input=text, capture_output=True, text=True, check=True).stdout
    return [None if r == "PANIC" else list(map(int, r.split())) for r in out.splitlines()]


def spec(name, pre, inputs, post):
    """The property over unbounded Python integers, independent of Z3 and Rust."""
    if name == "raft":
        (m, x, p), [n], (m2, x2, p2, adv) = pre, inputs, post
        return m2 == max(m, n) and x2 == max(x, n + 1) and adv == (m2 != m) and p2 == (p and not adv)
    [timeout, _], (cwnd, mss, ssthresh, _, fast, slow) = inputs, post
    if ssthresh < 2 * mss or cwnd < mss:
        return False
    if timeout:
        return cwnd == mss and slow and not fast and (not pre[5] or ssthresh == pre[2])
    return bool(fast) and (not pre[4] or list(pre) == list(post))
