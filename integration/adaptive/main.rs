//! A small executable Rust fragment with concrete and SMT-LIB interpretations.
use stateright::{Checker, Model, Property};
use std::cell::RefCell;

trait Word: Copy {
    fn num(x: u32) -> Self;
    fn and(self, b: Self) -> Self;
    fn or(self, b: Self) -> Self;
    fn xor(self, b: Self) -> Self;
    fn shl(self, b: Self) -> Self;
    fn shr(self, b: Self) -> Self;
    fn sub(self, b: Self) -> Self;
    fn if_eq(self, b: Self, yes: Self, no: Self) -> Self;
}
impl Word for u32 {
    fn num(x: u32) -> Self {
        x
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
        self.checked_shl(b).unwrap_or(0)
    }
    fn shr(self, b: Self) -> Self {
        self.checked_shr(b).unwrap_or(0)
    }
    fn sub(self, b: Self) -> Self {
        self.wrapping_sub(b)
    }
    fn if_eq(self, b: Self, yes: Self, no: Self) -> Self {
        if self == b {
            yes
        } else {
            no
        }
    }
}

// Emit topologically ordered definitions, avoiding exponential string expansion.
#[derive(Copy, Clone)]
struct Sym(usize);
thread_local! {static TERMS: RefCell<Vec<String>> = const {RefCell::new(Vec::new())};}
impl Sym {
    fn emit(s: String) -> Self {
        TERMS.with(|terms| {
            let mut terms = terms.borrow_mut();
            let i = terms.len();
            terms.push(s);
            Self(i)
        })
    }
    fn binary(self, op: &str, b: Self) -> Self {
        Self::emit(format!("({op} t{} t{})", self.0, b.0))
    }
}
impl Word for Sym {
    fn num(x: u32) -> Self {
        Self::emit(format!("(_ bv{x} 32)"))
    }
    fn and(self, b: Self) -> Self {
        self.binary("bvand", b)
    }
    fn or(self, b: Self) -> Self {
        self.binary("bvor", b)
    }
    fn xor(self, b: Self) -> Self {
        self.binary("bvxor", b)
    }
    fn shl(self, b: Self) -> Self {
        self.binary("bvshl", b)
    }
    fn shr(self, b: Self) -> Self {
        self.binary("bvlshr", b)
    }
    fn sub(self, b: Self) -> Self {
        self.binary("bvsub", b)
    }
    fn if_eq(self, b: Self, yes: Self, no: Self) -> Self {
        Self::emit(format!(
            "(ite (= t{} t{}) t{} t{})",
            self.0, b.0, yes.0, no.0
        ))
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Ack,
    Allocation,
    Queue,
    Monitor,
    Lock,
}
struct Case {
    kind: Kind,
    n: u32,
    depth: u32,
    mutant: bool,
    monitor: Vec<Vec<(u32, u32)>>,
}
type Data<W> = [W; 3];
impl Case {
    // Finite control edges. The classes each admit all n choices of payload.
    fn edges(&self, phase: u32) -> &[(u32, u32)] {
        match self.kind {
            Kind::Ack => {
                if phase == 0 {
                    &[(0, 0), (1, 1)]
                } else {
                    &[(2, 1), (3, 0)]
                }
            }
            Kind::Allocation => &[(0, 0), (1, 0), (2, 0)],
            Kind::Monitor => &self.monitor[phase as usize],
            Kind::Queue => &[(0, 0), (1, 0)],
            Kind::Lock => {
                if phase == 0 {
                    &[(0, 1)]
                } else {
                    &[(1, 1), (2, 0)]
                }
            }
        }
    }
    // Zero means safe. Rust branches are restricted to static configuration
    // and explicitly enumerated control edges. Data branches use if_eq.
    fn bad<W: Word>(&self, phase: u32, [x, y, z]: Data<W>) -> W {
        let zero = W::num(0);
        let one = W::num(1);
        match self.kind {
            Kind::Ack => {
                if phase == 1 {
                    y.and(x).xor(y)
                } else {
                    zero
                }
            }
            Kind::Allocation => x.and(y),
            Kind::Monitor => {
                if phase == 1 {
                    x.and(W::num(3)).xor(y)
                } else {
                    zero
                }
            }
            Kind::Queue => {
                // Head of a two-bit packed FIFO vs head of parallel bit planes.
                let head = y.and(one).or(z.and(one).shl(one));
                x.and(W::num(3)).xor(head)
            }
            Kind::Lock => x.and(x.sub(one)),
        }
    }
    fn step<W: Word>(&self, op: u32, i: W, [x, y, z]: Data<W>) -> Data<W> {
        let zero = W::num(0);
        let one = W::num(1);
        let bit = one.shl(i);
        match self.kind {
            // A leader collects replies, freezes a certificate, and resets.
            // Property: every certified responder actually acknowledged.
            Kind::Ack => match op {
                0 => [x.or(bit), y, z],
                1 => [x, if self.mutant { x.or(bit) } else { x }, z],
                2 => [x, y, z],
                _ => [zero; 3],
            },
            Kind::Allocation => {
                let clear = bit.xor(W::num(u32::MAX));
                match op {
                    0 => [y.and(bit).if_eq(zero, x.or(bit), x), y, z],
                    1 => [
                        x,
                        if self.mutant {
                            y.or(bit)
                        } else {
                            x.and(bit).if_eq(zero, y.or(bit), y)
                        },
                        z,
                    ],
                    _ => [x.and(clear), y.and(clear), z],
                }
            }
            Kind::Lock => match op {
                0 => [bit, y, z],
                1 => [if self.mutant { x.or(bit) } else { x }, y, z],
                _ => [zero; 3],
            },
            // Fixed-capacity FIFO of two-bit symbols initialized with zeros.
            // Shift out the head, append a symbol (op 0) or zero (op 1).
            Kind::Monitor => {
                // op 1 nondeterministically marks THIS enqueue. All later
                // inputs remain arbitrary. Phase 1 checks the marked head.
                let packed = x
                    .shr(W::num(if self.mutant { 1 } else { 2 }))
                    .or(i.shl(W::num(2 * (self.n - 1))));
                [packed, if op == 1 { i } else { y }, z]
            }
            Kind::Queue => {
                let sym = if op == 0 { i } else { zero };
                let top = W::num(self.n - 1);
                let packed = x
                    .shr(W::num(if self.mutant { 1 } else { 2 }))
                    .or(sym.shl(W::num(2 * (self.n - 1))));
                [
                    packed,
                    y.shr(one).or(sym.and(one).shl(top)),
                    z.shr(one).or(sym.shr(one).shl(top)),
                ]
            }
        }
    }
    fn choices(&self) -> u32 {
        if matches!(self.kind, Kind::Queue | Kind::Monitor) {
            4
        } else {
            self.n
        }
    }
    fn emit(&self) {
        // Explore phase reachability explicitly. Each edge contributes one
        // relation over symbolic data and a symbolic action payload.
        let mut phases = vec![0];
        let mut pos = 0;
        while pos < phases.len() {
            let phase = phases[pos];
            pos += 1;
            for &(op, to) in self.edges(phase) {
                if !phases.contains(&to) {
                    phases.push(to)
                }
                TERMS.with(|t| t.borrow_mut().clear());
                let data = ["x", "y", "z"].map(|s| Sym::emit(s.into()));
                let i = Sym::emit("i".into());
                let bad = self.bad(phase, data);
                let [a, b, c] = self.step(op, i, data);
                println!("EDGE {phase} {op} {to} {}", self.choices());
                TERMS.with(|t| {
                    for (j, s) in t.borrow().iter().enumerate() {
                        println!("(define-fun t{j} () (_ BitVec 32) {s})")
                    }
                });
                println!(
                    "(assert (and (= X t{}) (= Y t{}) (= Z t{}) (= bad t{})))",
                    a.0, b.0, c.0, bad.0
                );
            }
        }
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
struct State {
    d: u32,
    phase: u32,
    data: Data<u32>,
}
impl Model for Case {
    type State = State;
    type Action = u32;
    fn init_states(&self) -> Vec<State> {
        vec![State {
            d: 0,
            phase: 0,
            data: [0; 3],
        }]
    }
    fn actions(&self, s: &State, out: &mut Vec<u32>) {
        if s.d < self.depth {
            for &(op, _) in self.edges(s.phase) {
                out.extend((0..self.choices()).map(|i| op * self.choices() + i))
            }
        }
    }
    fn next_state(&self, s: &State, a: u32) -> Option<State> {
        if s.d >= self.depth {
            return None;
        }
        let op = a / self.choices();
        let &(_, to) = self.edges(s.phase).iter().find(|e| e.0 == op)?;
        Some(State {
            d: s.d + 1,
            phase: to,
            data: self.step(op, a % self.choices(), s.data),
        })
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |m, s| {
            m.bad(s.phase, s.data) == 0
        })]
    }
}
fn tree(m: &Case, s: State, path: &str) {
    println!(
        "{path}|{} {} {} {} {}",
        s.phase,
        s.data[0],
        s.data[1],
        s.data[2],
        m.bad(s.phase, s.data)
    );
    let mut actions = Vec::new();
    m.actions(&s, &mut actions);
    for a in actions {
        tree(m, m.next_state(&s, a).unwrap(), &format!("{path} {a}"));
    }
}
fn main() {
    let a: Vec<_> = std::env::args().collect();
    let kind = match a[2].as_str() {
        "ack" => Kind::Ack,
        "allocation" => Kind::Allocation,
        "queue" => Kind::Queue,
        "monitor" => Kind::Monitor,
        "lock" => Kind::Lock,
        _ => panic!("unknown model"),
    };
    let n: u32 = a[3].parse().unwrap();
    assert!((1..=16).contains(&n));
    let m = Case {
        monitor: (0..=n)
            .map(|d| {
                if d == 0 {
                    vec![(0, 0), (1, n)]
                } else {
                    vec![(0, d - 1)]
                }
            })
            .collect(),
        kind,
        n,
        depth: a[4].parse().unwrap(),
        mutant: match a[5].as_str() {
            "0" => false,
            "1" => true,
            _ => panic!(),
        },
    };
    assert!((1..=16).contains(&m.n) && m.depth <= 32);
    match a[1].as_str() {
        "emit" => m.emit(),
        "tree" => {
            assert!(m.depth <= 4 && m.n <= 4);
            tree(&m, m.init_states().remove(0), "");
        }
        "bfs" => {
            let c = m.checker().threads(1).spawn_bfs().join();
            assert!(c.is_done());
            if let Some(path) = c.discovery("safe") {
                println!("FAIL {:?}", path.into_actions())
            } else {
                println!("PASS {}", c.unique_state_count())
            }
        }
        "trace" => {
            let mut s = m.init_states().remove(0);
            for action in &a[6..] {
                s = m
                    .next_state(&s, action.parse().unwrap())
                    .expect("illegal action");
                println!(
                    "{} {} {} {} {}",
                    s.phase,
                    s.data[0],
                    s.data[1],
                    s.data[2],
                    m.bad(s.phase, s.data)
                )
            }
        }
        _ => panic!("unknown command"),
    }
}
