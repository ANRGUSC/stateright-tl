//! Transition functions written once and interpreted over machine integers
//! (Stateright) or Z3 bit-vectors (see smt.rs). The five small models are copied
//! from engine/main.rs. Raft and Reno are hand ports of the extracted methods,
//! checked against the native-slices binary by run.py.
use std::{fmt::Debug, hash::Hash};

pub trait Word: Copy {
    fn num(x: u64) -> Self;
    fn and(self, b: Self) -> Self;
    fn or(self, b: Self) -> Self;
    fn xor(self, b: Self) -> Self;
    fn shl(self, b: Self) -> Self;
    fn shr(self, b: Self) -> Self;
    /// Wrapping.
    fn sub(self, b: Self) -> Self;
    /// Plain Rust `+` and `*`: overflow is a panic here and a guard in smt.rs.
    fn add(self, b: Self) -> Self;
    fn mul(self, b: Self) -> Self;
    fn sat_add(self, b: Self) -> Self;
    fn if_eq(self, b: Self, yes: Self, no: Self) -> Self;
    fn if_lt(self, b: Self, yes: Self, no: Self) -> Self;
    fn ne(self, b: Self) -> Self {
        self.if_eq(b, Self::num(0), Self::num(1))
    }
    fn umax(self, b: Self) -> Self {
        self.if_lt(b, b, self)
    }
    fn umin(self, b: Self) -> Self {
        self.if_lt(b, self, b)
    }
}
macro_rules! concrete {
    ($t:ty) => {
        impl Word for $t {
            fn num(x: u64) -> Self {
                x as $t
            }
            fn and(self, b: Self) -> Self {
                self & b
            }
            fn or(self, b: Self) -> Self {
                self | b
            }
            fn xor(self, b: Self) -> Self {
                self ^ b
            }
            fn shl(self, b: Self) -> Self {
                self.checked_shl(b as u32).unwrap_or(0)
            }
            fn shr(self, b: Self) -> Self {
                self.checked_shr(b as u32).unwrap_or(0)
            }
            fn sub(self, b: Self) -> Self {
                self.wrapping_sub(b)
            }
            fn add(self, b: Self) -> Self {
                self.checked_add(b).expect("overflow")
            }
            fn mul(self, b: Self) -> Self {
                self.checked_mul(b).expect("overflow")
            }
            fn sat_add(self, b: Self) -> Self {
                self.saturating_add(b)
            }
            fn if_eq(self, b: Self, yes: Self, no: Self) -> Self {
                if self == b {
                    yes
                } else {
                    no
                }
            }
            fn if_lt(self, b: Self, yes: Self, no: Self) -> Self {
                if self < b {
                    yes
                } else {
                    no
                }
            }
        }
    };
}
concrete!(u32);
concrete!(u64);

/// A protocol with explicit control phases and N data words.
pub trait Proto<const N: usize>: Clone + Send + Sync + 'static {
    type C: Word + Hash + Eq + Debug + Send + Sync + Into<u64> + 'static;
    fn init(&self) -> [u64; N];
    /// (op, next phase) pairs. Each op admits every payload below `choices`.
    fn edges(&self, phase: u32) -> &[(u32, u32)];
    fn choices(&self) -> u32;
    fn step<W: Word>(&self, op: u32, i: W, s: [W; N]) -> [W; N];
    /// Nonzero means violated.
    fn bad<W: Word>(&self, phase: u32, s: [W; N]) -> W;
    /// Claimed sufficient bit-width. tests.rs proves it per size.
    fn narrow(&self) -> u32;
}

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Ack,
    Allocation,
    Queue,
    Monitor,
    Lock,
}
#[derive(Clone)]
pub struct Small {
    kind: Kind,
    n: u32,
    mutant: bool,
    monitor: Vec<Vec<(u32, u32)>>,
}
impl Small {
    pub fn new(kind: Kind, n: u32, mutant: bool) -> Self {
        assert!((1..=16).contains(&n));
        let monitor = (0..=n)
            .map(|d| {
                if d == 0 {
                    vec![(0, 0), (1, n)]
                } else {
                    vec![(0, d - 1)]
                }
            })
            .collect();
        Self {
            kind,
            n,
            mutant,
            monitor,
        }
    }
}
impl Proto<3> for Small {
    type C = u32;
    fn init(&self) -> [u64; 3] {
        [0; 3]
    }
    fn edges(&self, phase: u32) -> &[(u32, u32)] {
        match self.kind {
            Kind::Ack if phase == 0 => &[(0, 0), (1, 1)],
            Kind::Ack => &[(2, 1), (3, 0)],
            Kind::Allocation => &[(0, 0), (1, 0), (2, 0)],
            Kind::Monitor => &self.monitor[phase as usize],
            Kind::Queue => &[(0, 0), (1, 0)],
            Kind::Lock if phase == 0 => &[(0, 1)],
            Kind::Lock => &[(1, 1), (2, 0)],
        }
    }
    fn choices(&self) -> u32 {
        if matches!(self.kind, Kind::Queue | Kind::Monitor) {
            4
        } else {
            self.n
        }
    }
    fn narrow(&self) -> u32 {
        if matches!(self.kind, Kind::Queue | Kind::Monitor) {
            2 * self.n
        } else {
            self.n
        }
    }
    fn bad<W: Word>(&self, phase: u32, [x, y, z]: [W; 3]) -> W {
        let zero = W::num(0);
        let one = W::num(1);
        match self.kind {
            Kind::Ack if phase == 1 => y.and(x).xor(y),
            Kind::Monitor if phase == 1 => x.and(W::num(3)).xor(y),
            Kind::Ack | Kind::Monitor => zero,
            Kind::Allocation => x.and(y),
            Kind::Queue => {
                let head = y.and(one).or(z.and(one).shl(one));
                x.and(W::num(3)).xor(head)
            }
            Kind::Lock => x.and(x.sub(one)),
        }
    }
    fn step<W: Word>(&self, op: u32, i: W, [x, y, z]: [W; 3]) -> [W; 3] {
        let zero = W::num(0);
        let one = W::num(1);
        let bit = one.shl(i);
        match self.kind {
            Kind::Ack => match op {
                0 => [x.or(bit), y, z],
                1 => [x, if self.mutant { x.or(bit) } else { x }, z],
                2 => [x, y, z],
                _ => [zero; 3],
            },
            Kind::Allocation => {
                let clear = bit.xor(W::num(u64::MAX));
                match op {
                    0 => [y.and(bit).if_eq(zero, x.or(bit), x), y, z],
                    1 if self.mutant => [x, y.or(bit), z],
                    1 => [x, x.and(bit).if_eq(zero, y.or(bit), y), z],
                    _ => [x.and(clear), y.and(clear), z],
                }
            }
            Kind::Lock => match op {
                0 => [bit, y, z],
                1 => [if self.mutant { x.or(bit) } else { x }, y, z],
                _ => [zero; 3],
            },
            Kind::Monitor | Kind::Queue => {
                let sym = if self.kind == Kind::Monitor || op == 0 {
                    i
                } else {
                    zero
                };
                let packed = x
                    .shr(W::num(if self.mutant { 1 } else { 2 }))
                    .or(sym.shl(W::num(2 * (self.n as u64 - 1))));
                if self.kind == Kind::Monitor {
                    return [packed, if op == 1 { i } else { y }, z];
                }
                let top = W::num(self.n as u64 - 1);
                [
                    packed,
                    y.shr(one).or(sym.and(one).shl(top)),
                    z.shr(one).or(sym.shr(one).shl(top)),
                ]
            }
        }
    }
}

fn bits(x: u64) -> u32 {
    u64::BITS - x.leading_zeros()
}

/// raft-rs Progress::maybe_update with the postcondition of extraction/native.rs.
/// Words: matched, next_idx, paused, bad.
#[derive(Clone)]
pub struct Raft {
    pub size: u32,
    pub mutant: bool,
}
impl Proto<4> for Raft {
    type C = u64;
    fn init(&self) -> [u64; 4] {
        [3, 5, 1, 0]
    }
    fn edges(&self, _: u32) -> &[(u32, u32)] {
        &[(0, 0)]
    }
    fn choices(&self) -> u32 {
        self.size
    }
    fn narrow(&self) -> u32 {
        bits(self.size.max(5) as u64)
    }
    fn bad<W: Word>(&self, _: u32, s: [W; 4]) -> W {
        s[3]
    }
    fn step<W: Word>(&self, _: u32, n: W, [matched, next, paused, _]: [W; 4]) -> [W; 4] {
        let zero = W::num(0);
        let one = W::num(1);
        let update = matched.if_lt(n, one, zero);
        let m = update.if_eq(one, n, matched);
        let mut p = update.if_eq(one, zero, paused);
        let n1 = n.add(one);
        let nx = next.if_lt(n1, n1, next);
        if self.mutant {
            p = update.if_eq(one, one, p);
        }
        let bad = m
            .ne(matched.umax(n))
            .or(nx.ne(next.umax(n1)))
            .or(update.ne(m.ne(matched)))
            .or(p.ne(paused.and(update.xor(one))));
        [m, nx, p, bad]
    }
}

/// smoltcp Reno on_loss/on_rto with the postcondition of extraction/native.rs.
/// Words: cwnd, mss, ssthresh, rwnd, in_fast_recovery, in_rto_recovery, bad.
#[derive(Clone)]
pub struct Reno {
    pub size: u32,
    pub mutant: bool,
}
impl Proto<7> for Reno {
    type C = u64;
    fn init(&self) -> [u64; 7] {
        [2048, 1024, u64::MAX, 65536, 0, 0, 0]
    }
    fn edges(&self, _: u32) -> &[(u32, u32)] {
        &[(0, 0)]
    }
    fn choices(&self) -> u32 {
        self.size
    }
    /// All-ones stands for usize::MAX, so every finite value must stay below it.
    fn narrow(&self) -> u32 {
        bits((65536 + 3 * 1024).max((self.size as u64 - 1) / 2 * 1024 + 1))
    }
    fn bad<W: Word>(&self, _: u32, s: [W; 7]) -> W {
        s[6]
    }
    fn step<W: Word>(&self, _: u32, a: W, old: [W; 7]) -> [W; 7] {
        let [cwnd, mss, ssthresh, rwnd, fast, rto, _] = old;
        let zero = W::num(0);
        let one = W::num(1);
        let timeout = a.and(one);
        let flight = a.shr(one).mul(W::num(1024));
        let floor = W::num(2).mul(mss);
        let cut = flight.shr(one).umax(floor);
        // on_loss
        let window = cut.umin(rwnd).sat_add(W::num(3).mul(mss));
        let l_ss = fast.if_eq(zero, cut, ssthresh);
        let l_cwnd = fast.if_eq(zero, window, cwnd);
        // on_rto
        let mut r_ss = rto.if_eq(zero, cut, ssthresh);
        if self.mutant {
            r_ss = rto.if_eq(one, zero, r_ss);
        }
        let pick = |t: W, l: W| timeout.if_eq(one, t, l);
        let c = pick(mss, l_cwnd);
        let ss = pick(r_ss, l_ss);
        let f = pick(zero, one);
        let r = pick(one, rto);
        let changed = c.ne(cwnd).or(ss.ne(ssthresh)).or(f.ne(fast)).or(r.ne(rto));
        let bad = ss
            .if_lt(floor, one, zero)
            .or(c.if_lt(mss, one, zero))
            .or(pick(
                c.ne(mss).or(r.xor(one)).or(f).or(rto.and(ss.ne(ssthresh))),
                f.xor(one).or(fast.and(changed)),
            ));
        [c, mss, ss, rwnd, f, r, bad]
    }
}
