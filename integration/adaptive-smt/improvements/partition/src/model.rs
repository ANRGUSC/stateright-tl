//! Six small transition systems, plus one constructed separation (`scramble`). Each step function is written once over `Word`
//! and interpreted both on u32 and on 32-bit SMT terms.

/// Predicates return 1 or 0. All arithmetic is modulo 2^32 and next-state
/// values are truncated to the declared variable width by the engines.
pub trait Word: Clone {
    fn num(x: u32) -> Self;
    fn and(&self, b: &Self) -> Self;
    fn or(&self, b: &Self) -> Self;
    fn xor(&self, b: &Self) -> Self;
    fn add(&self, b: &Self) -> Self;
    fn sub(&self, b: &Self) -> Self;
    fn shl(&self, by: u32) -> Self;
    fn shr(&self, by: u32) -> Self;
    fn lt(&self, b: &Self) -> Self;
    fn eq(&self, b: &Self) -> Self;
    /// `self` is a predicate.
    fn ite(&self, yes: &Self, no: &Self) -> Self;

    fn not(&self) -> Self {
        self.xor(&Self::num(1))
    }
    fn is(&self, x: u32) -> Self {
        self.eq(&Self::num(x))
    }
    fn max(&self, b: &Self) -> Self {
        self.lt(b).ite(b, self)
    }
    fn min(&self, b: &Self) -> Self {
        self.lt(b).ite(self, b)
    }
}
impl Word for u32 {
    fn num(x: u32) -> u32 {
        x
    }
    fn and(&self, b: &u32) -> u32 {
        self & b
    }
    fn or(&self, b: &u32) -> u32 {
        self | b
    }
    fn xor(&self, b: &u32) -> u32 {
        self ^ b
    }
    fn add(&self, b: &u32) -> u32 {
        self.wrapping_add(*b)
    }
    fn sub(&self, b: &u32) -> u32 {
        self.wrapping_sub(*b)
    }
    fn shl(&self, by: u32) -> u32 {
        self << by
    }
    fn shr(&self, by: u32) -> u32 {
        self >> by
    }
    fn lt(&self, b: &u32) -> u32 {
        (self < b) as u32
    }
    fn eq(&self, b: &u32) -> u32 {
        (self == b) as u32
    }
    fn ite(&self, yes: &u32, no: &u32) -> u32 {
        if *self != 0 {
            *yes
        } else {
            *no
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Peterson,
    Dualrail,
    Abp,
    Gbn,
    Raft,
    Reno,
    Scramble,
}
pub const N: usize = 5;
pub type Vars<W> = [W; N];
pub struct Var {
    pub name: &'static str,
    pub width: u32,
    /// The author's label, fixed before measuring. Defines the "natural" mask.
    pub control: bool,
}
pub struct Model {
    pub kind: Kind,
    pub w: u32,
    pub mutant: bool,
    pub vars: Vec<Var>,
    pub init: Vars<u32>,
    /// Payload width of each action class.
    pub ops: Vec<u32>,
}
pub struct Step<W> {
    pub guard: W,
    pub next: Vars<W>,
    /// Violation of a property of this transition.
    pub bad: W,
}
pub fn low(w: u32) -> u32 {
    ((1u64 << w) - 1) as u32
}

impl Model {
    pub fn new(name: &str, w: u32, mutant: bool) -> Self {
        assert!((4..=16).contains(&w) && w.is_multiple_of(2));
        let c = |name, width| Var { name, width, control: true };
        let d = |name, width| Var { name, width, control: false };
        let (kind, vars, init, ops) = match name {
            "peterson" => (
                Kind::Peterson,
                vec![c("pc0", 2), c("pc1", 2), c("f0", 1), c("f1", 1), c("turn", 1)],
                [0; N],
                vec![0, 0],
            ),
            "dualrail" => (
                Kind::Dualrail,
                vec![c("valid", 1), c("lock", 1), d("word", w), d("shadow", w)],
                [0; N],
                vec![w, w / 2, w / 2, 0, 0],
            ),
            "abp" => (
                Kind::Abp,
                vec![c("ctl", 3), c("chan", 2), d("src", w), d("msg", w), d("dst", w)],
                [0; N],
                vec![w, 0, 0, 0, 0],
            ),
            "gbn" => (
                Kind::Gbn,
                vec![c("mode", 2), d("base", w), d("next", w), d("rcv", w)],
                [0; N],
                vec![0, 0, w, 0, 0, 0],
            ),
            "raft" => (
                Kind::Raft,
                vec![c("paused", 1), d("matched", w), d("next_idx", w + 1)],
                [1, 3, 5, 0, 0],
                vec![w],
            ),
            "reno" => (
                Kind::Reno,
                vec![c("fast", 1), c("rto", 1), d("cwnd", 8), d("ssthresh", w)],
                [0, 0, 4, low(w), 0],
                vec![w, w],
            ),
            // Constructed after the six above, only to show that a wide gap can
            // exist. An LFSR cycle of 2^w-1 steps steers a w-bit redundant register.
            "scramble" => (
                Kind::Scramble,
                vec![c("lfsr", w), d("word", w), d("shadow", w)],
                [1, 0, low(w), 0, 0],
                vec![w],
            ),
            _ => panic!("unknown model"),
        };
        Model { kind, w, mutant, vars, init, ops }
    }
    pub fn natural(&self) -> u32 {
        (0..self.vars.len()).map(|v| (self.vars[v].control as u32) << v).sum()
    }
    pub fn full(&self) -> u32 {
        low(self.vars.len() as u32)
    }

    /// State invariant to check. 1 means violated.
    pub fn bad<W: Word>(&self, s: &Vars<W>) -> W {
        let [a, b, c, d, e] = s;
        match self.kind {
            Kind::Peterson => a.is(3).and(&b.is(3)),
            // Two complementary copies of a register agree once loaded.
            Kind::Dualrail => a.and(&c.xor(d).is(low(self.w)).not()),
            // An acknowledged payload is the one the sender submitted.
            Kind::Abp => Self::acked(a).and(&e.eq(c).not()),
            Kind::Gbn => {
                let far = |x: &W| W::num(4).lt(&x.sub(b).and(&W::num(low(self.w))));
                far(c).or(&far(d))
            }
            Kind::Raft | Kind::Reno => W::num(0),
            Kind::Scramble => b.xor(c).is(low(self.w)).not(),
        }
    }
    // abp control word: bit 0 sender busy, bit 1 sender bit, bit 2 receiver bit.
    fn acked<W: Word>(ctl: &W) -> W {
        let differ = ctl.shr(1).xor(&ctl.shr(2)).and(&W::num(1));
        ctl.and(&W::num(1)).and(&differ)
    }

    #[inline(always)]
    pub fn step<W: Word>(&self, op: usize, i: &W, s: &Vars<W>) -> Step<W> {
        let n = |x: u32| W::num(x);
        let yes = n(1);
        let mut t = s.clone();
        let mut bad = n(0);
        let [a, b, c, d, e] = s;
        let m = low(self.w);
        let guard = match (self.kind, op) {
            // Process p: raise flag, yield the turn, wait, leave.
            (Kind::Peterson, p) => {
                let (pc, other) = (&s[p], &s[3 - p]);
                let free = other.is(0).or(&e.is(p as u32));
                let free = if self.mutant { yes.clone() } else { free };
                t[p] = pc.add(&yes).and(&n(3));
                t[2 + p] = pc.is(0).ite(&yes, &pc.is(3).ite(&n(0), &s[2 + p]));
                t[4] = pc.is(1).ite(&n(1 - p as u32), e);
                pc.is(2).not().or(&free)
            }
            (Kind::Dualrail, 0) => {
                t[0] = yes.clone();
                t[2] = i.clone();
                t[3] = i.xor(&n(m));
                b.not()
            }
            (Kind::Dualrail, 1) => {
                let half = n(low(self.w / 2));
                let hi = half.xor(&n(m));
                t[2] = c.and(&hi).or(i);
                let j = if self.mutant { i.clone() } else { i.xor(&half) };
                t[3] = d.and(&hi).or(&j);
                b.not()
            }
            (Kind::Dualrail, 2) => {
                let half = n(low(self.w / 2));
                let top = i.shl(self.w / 2);
                t[2] = c.and(&half).or(&top);
                t[3] = d.and(&half).or(&top.xor(&half.xor(&n(m))));
                b.not()
            }
            (Kind::Dualrail, 3) => {
                t[2] = d.clone();
                t[3] = c.clone();
                yes
            }
            (Kind::Dualrail, _) => {
                t[1] = b.not();
                yes
            }
            // Alternating bit: submit, transmit, lose, receive, acknowledge.
            (Kind::Abp, 0) => {
                t[0] = a.or(&yes);
                t[2] = i.clone();
                a.and(&yes).is(0)
            }
            (Kind::Abp, 1) => {
                t[1] = a.shr(1).and(&yes).add(&yes);
                t[3] = c.clone();
                a.and(&yes)
            }
            (Kind::Abp, 2) => {
                t[1] = n(0);
                b.is(0).not()
            }
            (Kind::Abp, 3) => {
                t[0] = a.xor(&n(4));
                t[4] = d.clone();
                let fresh = b.sub(&yes).eq(&a.shr(2));
                let fresh = if self.mutant { yes } else { fresh };
                b.is(0).not().and(&fresh)
            }
            (Kind::Abp, _) => {
                t[0] = a.xor(&n(3));
                Self::acked(a)
            }
            // Go-back-N, window 4: send, deliver, ack, timeout, rewind, probe.
            (Kind::Gbn, 0) => {
                let used = c.sub(b).and(&n(m));
                t[2] = c.add(&yes);
                a.is(0).and(&used.lt(&n(if self.mutant { 5 } else { 4 })))
            }
            (Kind::Gbn, 1) => {
                t[3] = d.add(&yes);
                c.sub(d).sub(&yes).and(&n(m)).lt(&n(4))
            }
            (Kind::Gbn, 2) => {
                let got = i.sub(b).and(&n(m));
                t[0] = n(0);
                t[1] = i.clone();
                // A late ack may overtake a rewound `next`.
                t[2] = c.sub(b).and(&n(m)).lt(&got).ite(i, c);
                got.is(0).not().and(&d.sub(b).and(&n(m)).lt(&got).not())
            }
            (Kind::Gbn, 3) => {
                t[0] = yes;
                a.is(0).and(&c.eq(b).not())
            }
            (Kind::Gbn, 4) => {
                t[0] = n(2);
                t[2] = b.clone();
                a.is(1)
            }
            (Kind::Gbn, _) => {
                t[0] = n(0);
                t[2] = b.add(&yes);
                a.is(2)
            }
            // raft-rs Progress::maybe_update.
            (Kind::Raft, _) => {
                let adv = b.lt(i);
                let after = i.add(&yes);
                t[0] = adv.ite(&n(self.mutant as u32), a);
                t[1] = adv.ite(i, b);
                t[2] = c.lt(&after).ite(&after, c);
                let ok = t[1].eq(&b.max(i));
                let ok = ok.and(&t[2].eq(&c.max(&after)));
                bad = ok.and(&t[0].eq(&a.and(&adv.not()))).not();
                yes
            }
            // smoltcp Reno on_loss, on_rto. Unit 512 bytes, so MSS is 2 and a
            // flight of i segments halves to i units. rwnd is 128.
            (Kind::Reno, 0) => {
                let half = i.max(&n(4));
                t[0] = yes.clone();
                t[2] = a.ite(c, &half.min(&n(128)).add(&n(6)));
                t[3] = a.ite(d, &half);
                bad = t[3].lt(&n(4)).or(&t[2].lt(&n(2)));
                yes
            }
            (Kind::Reno, _) => {
                t[0] = n(0);
                t[1] = yes.clone();
                t[2] = n(2);
                let again = if self.mutant { n(0) } else { d.clone() };
                t[3] = b.ite(&again, &i.max(&n(4)));
                bad = t[3].lt(&n(4)).or(&b.and(&t[3].eq(d).not()));
                yes
            }
            (Kind::Scramble, _) => {
                let taps: &[u32] = match self.w {
                    4 => &[3, 2],
                    8 => &[7, 5, 4, 3],
                    12 => &[11, 5, 3, 0],
                    _ => panic!("no feedback polynomial for this width"),
                };
                let bit = taps.iter().fold(n(0), |x, &k| x.xor(&a.shr(k)));
                t[0] = a.shl(1).or(&bit.and(&yes)).and(&n(m));
                let load = a.and(&n(7)).is(5);
                t[1] = load.ite(i, b);
                let flip = if self.mutant { a.is(13).not() } else { yes.clone() };
                t[2] = load.ite(&i.xor(&flip.ite(&n(m), &n(0))), c);
                yes
            }
        };
        Step { guard, next: t, bad }
    }
}
