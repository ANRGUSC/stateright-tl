use crate::bfs::{bfs, model, replay, Control, Verdict};
use crate::models::{Kind::*, Proto, Raft, Reno, Small, Word};
use crate::race::race;
use crate::smt::{lift, smt, solver, Encoding, Gate, Sym, Unroll};

use stateright::Model;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::Arc;
use std::time::Duration;
use z3::ast::{Bool, BV};
use z3::{SatResult, Solver};

const KINDS: [crate::models::Kind; 5] = [Ack, Allocation, Queue, Monitor, Lock];
const ENCODINGS: [&str; 10] = [
    "nfsq", "-", "p", "q", "nsq", "fq", "nf", "fsqp", "nfsqo", "qo",
];

/// Every enabled path up to `depth`: Z3 admits it, admits no other resulting state
/// or property value, and admits no action outside the native list.
fn differential<const N: usize, P: Proto<N>>(p: &P, depth: usize, e: Encoding) -> usize {
    let (s, mut u) = (solver(e, 0), Unroll::new(p, e));
    let m = model(p, &Default::default());
    let mut rows = vec![vec![]];
    let mut checked = 0;
    let pin = |u: &Unroll<P, N>, path: &[u32]| -> Vec<Bool> {
        let n = p.choices();
        let pairs = u.actions.iter().zip(path);
        pairs
            .map(|((o, i), a)| {
                o.eq(BV::from_u64((a / n) as u64, 2))
                    & i.eq(BV::from_u64((a % n) as u64, i.get_size()))
            })
            .collect()
    };
    for d in 0..=depth {
        let mut guard = Bool::from_bool(true);
        if d > 0 {
            let c;
            (c, guard) = u.extend();
            s.assert(&c);
        }
        let bad = u.bad();
        let mut next = vec![];
        for path in &rows {
            let state = replay(p, path).unwrap();
            let native_bad: u64 = p.bad(state.phase, state.data).into();
            let mut same = vec![
                guard.clone(),
                u.phase.eq(BV::from_u64(state.phase as u64, 8)),
                bad.eq(Bool::from_bool(native_bad != 0)),
            ];
            for (x, &v) in u.data.iter().zip(&state.data) {
                same.push(x.eq(BV::from_u64(v.into(), x.get_size())));
            }
            s.push();
            s.assert(Bool::and(&pin(&u, path)));
            assert_eq!(s.check(), SatResult::Sat, "{path:?} missing");
            s.assert(Bool::and(&same).not());
            assert_eq!(s.check(), SatResult::Unsat, "{path:?} differs");
            s.pop(1);
            checked += 1;
            let mut actions = vec![];
            m.actions(&state, &mut actions);
            next.extend(actions.iter().map(|&a| [&path[..], &[a]].concat()));
        }
        // Count native continuations per prefix and exclude all others.
        if d > 0 {
            for siblings in rows.chunk_by(|a, b| a[..d - 1] == b[..d - 1]) {
                s.push();
                s.assert(Bool::and(&pin(&u, &siblings[0][..d - 1])));
                for path in siblings {
                    s.assert(pin(&u, path)[d - 1].not());
                }
                assert_eq!(s.check(), SatResult::Unsat, "extra action");
                s.pop(1);
            }
        }
        rows = next;
    }
    checked
}

fn verdicts<const N: usize, P: Proto<N>>(p: &P, depth: usize, mutant: bool) {
    let explicit = bfs(p, Some(depth), &Default::default());
    let expect = |v: Verdict, who: &str| match (&explicit, v) {
        (Verdict::Safe { .. }, Verdict::Safe { .. }) => assert!(!mutant),
        // Both engines search depth by depth. A one-shot query may return a longer one.
        (Verdict::Unsafe(a), Verdict::Unsafe(b)) => {
            assert!(mutant && (a.len() == b.len() || who.contains('o') && a.len() <= b.len()))
        }
        (a, b) => panic!("{who}: {a:?} vs {b:?}"),
    };
    expect(explicit.clone(), "bfs");
    for name in ENCODINGS {
        let e = Encoding::parse(name);
        let (v, _) = smt(p, depth, e, 20_000, &Default::default(), &|| false);
        expect(v, name);
        assert!(differential(p, 2, e) > 2);
    }
    assert!(differential(p, 3, Encoding::parse("nfsq")) > 3);
    for head in [0, 5] {
        let e = Encoding::parse("nfsq");
        let o = race(p, depth, e, Duration::from_millis(head), 20_000);
        expect(o.verdict, "race");
    }
}

#[test]
fn every_encoding_matches_native_rust_and_catches_mutants() {
    for mutant in [false, true] {
        for kind in KINDS {
            verdicts(&Small::new(kind, 3, mutant), 4, mutant);
        }
        verdicts(&Raft { size: 8, mutant }, 3, mutant);
        verdicts(&Reno { size: 7, mutant }, 3, mutant);
    }
}

/// Step simulation: from related states, related inputs give related states, equal
/// property truth and no overflow. With the related initial states, the narrow
/// model equals the native-width one at every depth. Returns false if refuted.
fn width_suffices<const N: usize, P: Proto<N>>(p: &P, narrow: u32) -> bool {
    let wide = 8 * size_of::<P::C>() as u32;
    if narrow >= wide {
        return true;
    }
    // A word starting at MAX may also relate all-ones to all-ones.
    let init = p.init();
    let related = |j: usize, x: &BV, y: &BV| {
        let ones = |w| BV::from_u64(u64::MAX, w);
        let same = x.zero_ext(wide - narrow).eq(y);
        if init[j] == u64::MAX {
            same & x.eq(ones(narrow)).not() | x.eq(ones(narrow)) & y.eq(ones(wide))
        } else {
            same
        }
    };
    let fixed = |j: usize| N == 7 && (j == 1 || j == 3); // Reno mss and rwnd
    let mut j = 0;
    let vars = [(); N].map(|_| {
        j += 1;
        let make = |w| {
            if fixed(j - 1) {
                BV::from_u64(init[j - 1], w)
            } else {
                BV::new_const(format!("v{}_{w}", j - 1), w)
            }
        };
        (make(narrow), make(wide))
    });
    let (xs, ys) = (vars.clone().map(|v| v.0), vars.map(|v| v.1));
    let (i, k) = (BV::new_const("i", narrow), BV::new_const("i64", wide));
    let s = Solver::new_for_logic("QF_BV").unwrap();
    s.assert(k.bvult(BV::from_u64(p.choices() as u64, wide)));
    s.assert(i.zero_ext(wide - narrow).eq(&k));
    let mut ok = init
        .iter()
        .all(|&v| v == u64::MAX || v < 1 << narrow.min(63));
    ok &= narrow > 63 || (p.choices() as u64 - 1) < 1 << narrow;
    for j in 0..N {
        s.assert(related(j, &xs[j], &ys[j]));
    }
    let mut phases = vec![0];
    let mut at = 0;
    while at < phases.len() {
        let phase = phases[at];
        at += 1;
        let ([b], _) = lift(narrow, &xs, |s: [Sym; N]| [p.bad(phase, s)]);
        let ([c], _) = lift(wide, &ys, |s: [Sym; N]| [p.bad(phase, s)]);
        let zero = |x: &BV| x.eq(BV::from_u64(0, x.get_size()));
        let mut claims = vec![zero(&b).eq(zero(&c))];
        for &(op, to) in p.edges(phase) {
            if !phases.contains(&to) {
                phases.push(to)
            }
            let step = |w, vars: &[BV; N], input: &BV| {
                let input = input.clone();
                lift(w, vars, |s| p.step(op, Sym::input(input), s))
            };
            let (a, g) = step(narrow, &xs, &i);
            let (b, h) = step(wide, &ys, &k);
            claims.extend(g);
            // Wide overflow cannot be excluded for arbitrary Raft or Reno states
            // unless the narrow run excludes it, which `g` and `related` give.
            claims.extend(h);
            for j in 0..N {
                claims.push(if fixed(j) {
                    a[j].eq(&xs[j]) & b[j].eq(&ys[j])
                } else {
                    related(j, &a[j], &b[j])
                });
            }
        }
        s.push();
        s.assert(Bool::and(&claims).not());
        let result = s.check();
        assert_ne!(result, SatResult::Unknown);
        ok &= result == SatResult::Unsat;
        s.pop(1);
    }
    ok
}

#[test]
fn narrow_widths_are_proved_sufficient() {
    for mutant in [false, true] {
        for kind in KINDS {
            for n in 1..=16 {
                let p = Small::new(kind, n, mutant);
                assert!(width_suffices(&p, p.narrow()), "n={n}");
                if n == 4 {
                    assert!(!width_suffices(&p, p.narrow() - 1), "too narrow accepted");
                }
            }
        }
        for size in (0..=12).map(|k| 1 << k) {
            let p = Raft { size, mutant };
            assert!(width_suffices(&p, p.narrow()), "raft {size}");
            let p = Reno { size, mutant };
            assert!(width_suffices(&p, p.narrow()), "reno {size}");
        }
        let (p, q) = (Raft { size: 64, mutant }, Reno { size: 4096, mutant });
        assert!(!width_suffices(&p, p.narrow() - 1));
        assert!(!width_suffices(&q, q.narrow() - 1));
    }
}

#[test]
fn depth_bound_is_exact() {
    // The shortest witness has length k. Depth k-1 must pass and k must fail.
    for kind in KINDS {
        let p = Small::new(kind, 3, true);
        let Verdict::Unsafe(path) = bfs(&p, None, &Default::default()) else {
            panic!()
        };
        let k = path.len();
        assert!(
            matches!(bfs(&p, Some(k), &Default::default()), Verdict::Unsafe(a) if a.len() == k)
        );
        if k > 1 {
            let v = bfs(&p, Some(k - 1), &Default::default());
            assert!(matches!(v, Verdict::Safe { depth: Some(d), .. } if d == k - 1));
        }
    }
    let raft = Raft {
        size: 2048,
        mutant: false,
    };
    let v = bfs(&raft, None, &Default::default());
    assert!(matches!(
        v,
        Verdict::Safe {
            depth: None,
            states: Some(2045)
        }
    ));
}

/// Raises the cancel flag at the k-th property evaluation.
#[derive(Clone)]
struct CancelAt {
    p: Small,
    left: Arc<AtomicUsize>,
    control: Arc<Control>,
}
impl Proto<3> for CancelAt {
    type C = u32;
    fn init(&self) -> [u64; 3] {
        self.p.init()
    }
    fn edges(&self, phase: u32) -> &[(u32, u32)] {
        self.p.edges(phase)
    }
    fn choices(&self) -> u32 {
        self.p.choices()
    }
    fn narrow(&self) -> u32 {
        self.p.narrow()
    }
    fn step<W: Word>(&self, op: u32, i: W, s: [W; 3]) -> [W; 3] {
        self.p.step(op, i, s)
    }
    fn bad<W: Word>(&self, phase: u32, s: [W; 3]) -> W {
        if self.left.fetch_sub(1, Relaxed) == 1 {
            self.control.cancel.store(true, Relaxed);
        }
        self.p.bad(phase, s)
    }
}
/// Cancelling at any point of a violating run yields a valid witness or Unknown.
/// Emptied actions must not reach Stateright's path reconstruction, which panics.
#[test]
fn cancelling_a_violating_run_keeps_the_witness_valid() {
    let (mut found, mut unknown) = (0, 0);
    for depth in [Some(2), None] {
        for k in 1..200 {
            let control = Arc::new(Control::default());
            let p = CancelAt {
                p: Small::new(Allocation, 3, true),
                left: Arc::new(AtomicUsize::new(k)),
                control: control.clone(),
            };
            match bfs(&p, depth, &control) {
                Verdict::Unsafe(_) => found += 1,
                Verdict::Unknown(_) => unknown += 1,
                v => panic!("{v:?}"),
            }
        }
    }
    assert!(found > 0 && unknown > 0);
}

#[test]
fn cancelled_or_timed_out_is_never_safe() {
    let p = Small::new(Allocation, 10, false);
    let control = Arc::new(Control::default());
    control.cancel.store(true, Relaxed);
    assert!(matches!(bfs(&p, Some(8), &control), Verdict::Unknown(_)));
    for delay in [0, 1, 5, 20] {
        let control = Arc::new(Control::default());
        let other = control.clone();
        let t = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(delay));
            other.cancel.store(true, Relaxed);
        });
        let v = bfs(&Small::new(Queue, 12, false), None, &control);
        assert!(matches!(v, Verdict::Unknown(_)), "{v:?}");
        t.join().unwrap();
    }
    let e = Encoding::parse("-");
    let big = Small::new(Allocation, 16, false);
    let (v, _) = smt(&big, 16, e, 1, &Default::default(), &|| false);
    assert!(matches!(v, Verdict::Unknown(_)), "{v:?}");
}

/// An interrupt that lands just after a satisfiable check leaves Z3 cancelled, so the
/// model cannot be read. That used to panic and leave the race waiting forever.
#[test]
fn interrupting_a_satisfiable_check_is_a_witness_or_unknown() {
    let p = Small::new(Lock, 3, true);
    let e = Encoding::parse("nfsqo");
    let ctx = z3::Context::thread_local();
    let (mut found, mut unknown) = (0, 0);
    for delay in 0..3000 {
        let (gate, stop, done) = (
            Gate::default(),
            AtomicBool::new(false),
            AtomicBool::new(false),
        );
        std::thread::scope(|scope| {
            let handle = ctx.handle();
            let (gate, stop, done) = (&gate, &stop, &done);
            scope.spawn(move || {
                gate.wait_until_solving(done);
                let start = std::time::Instant::now();
                while start.elapsed() < Duration::from_nanos(delay % 1000 * 1000) {}
                stop.store(true, Relaxed);
                while !done.load(Relaxed) {
                    gate.interrupt(&handle);
                }
            });
            let run = || smt(&p, 4, e, 20_000, gate, &|| stop.load(Relaxed)).0;
            let v = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
            done.store(true, Relaxed);
            match v.expect("interrupted run panicked") {
                Verdict::Unsafe(_) => found += 1,
                Verdict::Unknown(_) => unknown += 1,
                v => panic!("{v:?}"),
            }
        });
    }
    assert!(found > 0 && unknown > 0, "{found} {unknown}");
}

/// Panics when asked for its narrow width, which only the SMT engine does, always and
/// before it looks at the stop flag.
#[derive(Clone)]
struct BrokenForSmt(Small);
impl Proto<3> for BrokenForSmt {
    type C = u32;
    fn init(&self) -> [u64; 3] {
        self.0.init()
    }
    fn edges(&self, phase: u32) -> &[(u32, u32)] {
        self.0.edges(phase)
    }
    fn choices(&self) -> u32 {
        self.0.choices()
    }
    fn narrow(&self) -> u32 {
        panic!("broken")
    }
    fn step<W: Word>(&self, op: u32, i: W, s: [W; 3]) -> [W; 3] {
        self.0.step(op, i, s)
    }
    fn bad<W: Word>(&self, phase: u32, s: [W; 3]) -> W {
        self.0.bad(phase, s)
    }
}
#[test]
fn a_panic_in_the_smt_engine_ends_the_race() {
    let (send, recv) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let p = BrokenForSmt(Small::new(Lock, 3, false));
        let run = || race(&p, 3, Encoding::parse("nfsqo"), Duration::ZERO, 20_000).winner;
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
        send.send(r.is_err()).unwrap();
    });
    assert_eq!(recv.recv_timeout(Duration::from_secs(20)), Ok(true));
}
