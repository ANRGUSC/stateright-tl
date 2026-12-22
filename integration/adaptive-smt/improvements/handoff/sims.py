"""Independent cycle-accurate simulators, written from the design intent and not from
the yosys output. State names match the flattened RTL so the two can be compared.
step(inputs) returns the set of violated assertions seen in the CURRENT cycle, then clocks."""


class Fifo:
    inputs = dict(push=1, pop=1, mark=1, din="W")

    def __init__(self, N, W, BUG=0, **_):
        self.N, self.W, self.BUG = N, W, BUG
        self.s = dict(wp=1, rp=1, tp=0, full=0, tv=0, td=0,
                      **{f"slot[{i}].mem": 0 for i in range(N)})

    def widths(self):
        return dict(wp=self.N, rp=self.N, tp=self.N, full=1, tv=1, td=self.W,
                    **{f"slot[{i}].mem": self.W for i in range(self.N)})

    def step(self, push, pop, mark, din):
        s, n = self.s, dict(self.s)
        def rot(x):
            return (x << 1 | x >> self.N - 1) & (1 << self.N) - 1
        def read(sel):
            word = 0
            for i in range(self.N):
                if sel >> i & 1:
                    word |= s[f"slot[{i}].mem"]
            return word
        pushing = push and (self.BUG or not s["full"])
        popping = pop and (s["full"] or s["wp"] != s["rp"])
        hit = popping and s["rp"] == s["tp"]
        bad = bool(s["tv"] and read(s["tp"]) != s["td"]
                   or s["tv"] and hit and read(s["rp"]) != s["td"])
        if pushing:
            for i in range(self.N):
                if s["wp"] >> i & 1:
                    n[f"slot[{i}].mem"] = din
            n["wp"] = rot(s["wp"])
        if popping:
            n["rp"] = rot(s["rp"])
        if pushing != popping:
            n["full"] = int(bool(pushing and rot(s["wp"]) == s["rp"]))
        if pushing and mark and not s["tv"]:
            n.update(tv=1, tp=s["wp"], td=din)
        elif hit:
            n.update(tv=0, tp=0)
        self.s = n
        return bad


class Arbiter:
    def __init__(self, N, W, BUG=0, BL=4, STALL=1):
        self.N, self.W, self.BUG, self.BL, self.STALL = N, W, BUG, BL, STALL
        self.inputs = dict(ready_in=1, req=N, din=N * W)
        self.s = dict(busy=0, gnt=0, own=0, cnt=0, qv=0, q1=0, q2=0)

    def widths(self):
        return dict(busy=1, gnt=self.N, own=(self.N - 1).bit_length(),
                    cnt=(self.BL - 1).bit_length(), qv=1, q1=self.W, q2=self.W)

    def step(self, ready_in, req, din):
        s, n = self.s, dict(self.s)
        lanes = [din >> i * self.W & (1 << self.W) - 1 for i in range(self.N)]
        bad = bool(s["qv"] and s["q1"] != s["q2"])
        beat = s["busy"] and (ready_in or not self.STALL)
        n["qv"] = int(bool(beat))
        first = next((i for i in range(self.N) if req >> i & 1), None)
        if beat:
            n["q1"] = 0
            for i, lane in enumerate(lanes):
                if s["gnt"] >> i & 1:
                    n["q1"] |= lane
            n["q2"] = lanes[s["own"]] if s["own"] < self.N else 0
        if not s["busy"]:
            if first is not None:
                n.update(busy=1, gnt=1 << first, own=first, cnt=self.BL - 1)
        elif beat and s["cnt"] == 0:
            if self.BUG and first is not None:
                n.update(gnt=1 << first, cnt=self.BL - 1)
            else:
                n.update(busy=0, gnt=0)
        elif beat:
            n["cnt"] = s["cnt"] - 1
        self.s = n
        return bad


class Pipe:
    inputs = dict(iv=1, mark=1, oready=1, din="W")

    def __init__(self, N, W, BUG=0, **_):
        self.N, self.W, self.BUG = N, W, BUG
        self.s = {k: 0 for k in self.widths()}

    def widths(self):
        out = dict(tb=1, td=self.W)
        for i in range(self.N):
            out.update({f"st[{i}].s.{k}": self.W if k in ("d", "sd") else 1
                        for k in ("v", "t", "d", "sv", "st", "sd")})
        return out

    def step(self, iv, mark, oready, din):
        s, n = self.s, dict(self.s)
        top = (1 << self.W) - 1
        def f(i, x):
            return ((x << 1 | x >> self.W - 1) + 2 * i + 1) & top
        def reg(i, k):
            return s[f"st[{i}].s.{k}"]
        bad, want, tag = False, s["td"], int(mark and not s["tb"])
        token = (iv, tag, din)                       # what the previous stage offers
        for i in range(self.N):
            want = f(i, want)
            bad |= bool(reg(i, "v") and reg(i, "t") and reg(i, "d") != want
                        or reg(i, "sv") and reg(i, "st") and reg(i, "sd") != want)
            valid, mine, data = token[0], token[1], f(i, token[2])
            sink = oready if i == self.N - 1 else not reg(i + 1, "sv")
            put = {}
            if not reg(i, "v") or sink:
                if reg(i, "sv"):
                    put = dict(v=1, t=reg(i, "st"), d=reg(i, "sd"), sv=0, st=0)
                else:
                    put = dict(v=int(bool(valid)), t=int(bool(valid and mine)), d=data)
            elif valid and not reg(i, "sv"):
                put = dict(sv=1, st=int(bool(mine)), sd=data)
            n.update({f"st[{i}].s.{k}": x for k, x in put.items()})
            token = (reg(i, "v"), reg(i, "t"), reg(i, "d"))
        if iv and not reg(0, "sv") and tag:
            n.update(tb=1, td=din)
        elif token[0] and token[1] and (oready or self.BUG):
            n["tb"] = 0
        self.s = n
        return bad


class Credit:
    inputs = dict(want=1, ret=1)

    def __init__(self, N, W, BUG=0, **_):
        self.N, self.W, self.BUG = N, W, BUG
        self.s = dict(fsm=1, can=1, credits=2)

    def widths(self):
        return dict(fsm=self.N, can=1, credits=self.W)

    def step(self, want, ret):
        s = self.s
        send = bool(s["fsm"] & 1 and want and s["can"])
        give = bool(ret and s["credits"] != (1 << self.W) - 1)
        after = (s["credits"] + give - send) % (1 << self.W)
        can = s["can"]
        if send or give:
            can = int((s["credits"] if self.BUG else after) != 0)
        bad = send and s["credits"] == 0
        self.s = dict(fsm=(s["fsm"] << 1 | s["fsm"] >> self.N - 1) & (1 << self.N) - 1,
                      can=can, credits=after)
        return bad


SIMS = dict(fifo=Fifo, arbiter=Arbiter, pipe=Pipe, credit=Credit)
