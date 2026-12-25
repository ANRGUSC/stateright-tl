#![cfg(feature = "temporal")]
//! Fair CTL* against an oracle that enumerates recurrent edge sets, and
//! against the separate fair LTL backend.
use stateright::{Model, temporal::*};

/// Edges carry a class label. States are bytes.
#[derive(Clone, Debug)]
struct Net {
    init: Vec<u8>,
    edges: Vec<(u8, u8, u8)>,
}
impl Model for Net {
    type State = u8;
    type Action = (u8, u8);
    fn init_states(&self) -> Vec<u8> {
        self.init.clone()
    }
    fn actions(&self, s: &u8, out: &mut Vec<(u8, u8)>) {
        out.extend(self.edges.iter().filter(|e| e.0 == *s).map(|e| (e.1, e.2)))
    }
    fn next_state(&self, _: &u8, a: (u8, u8)) -> Option<u8> {
        Some(a.1)
    }
}
type Star = CtlStar<u8>;
type Fair = Fairness<u8, (u8, u8)>;

fn at(s: u8) -> Star {
    CtlStar::state("at", move |&v| v == s)
}
fn taking(label: u8, strong: bool) -> Fair {
    let test = move |_: &u8, a: &(u8, u8), _: &u8| a.0 == label;
    if strong {
        Fairness::strong("label", test)
    } else {
        Fairness::weak("label", test)
    }
}
fn graph(m: &Net) -> Graph<'_, Net> {
    Graph::explore(m, Mode::Terminal, Limits::default()).unwrap()
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }
}

/// strong, label, optional mask of states that count as enabled
type Class = (bool, u8, Option<u8>);
fn random_case(r: &mut Rng) -> (Net, Mode, Vec<Class>) {
    let n = 2 + r.below(3) as u8;
    let mut edges = vec![];
    for _ in 0..1 + r.below(8) {
        let e = (
            r.below(n.into()) as u8,
            r.below(3) as u8,
            r.below(n.into()) as u8,
        );
        if !edges.contains(&e) {
            edges.push(e);
        }
    }
    let mode = [Mode::Terminal, Mode::Tlc][r.below(2) as usize];
    let classes = (0..r.below(4))
        .map(|_| {
            let mask = (r.below(4) == 0).then(|| r.below(16) as u8);
            (r.below(2) == 0, r.below(3) as u8, mask)
        })
        .collect();
    let init = (0..n).collect();
    (Net { init, edges }, mode, classes)
}
fn fairness(classes: &[Class]) -> Vec<Fair> {
    classes
        .iter()
        .map(|&(strong, label, mask)| {
            let f = taking(label, strong);
            match mask {
                None => f,
                Some(m) => f.enabled(move |&s| m >> s & 1 == 1),
            }
        })
        .collect()
}

/// A run eventually uses exactly some strongly connected set of edges
/// infinitely often. Decide each obligation directly on every such set.
struct Oracle {
    n: usize,
    /// source, label (none for a completion step), target
    edges: Vec<(usize, Option<u8>, usize)>,
    /// Node masks of the fair recurrent sets
    recurrent: Vec<u32>,
}
impl Oracle {
    fn new(m: &Net, mode: Mode, classes: &[Class]) -> Self {
        let n = m.init.len();
        let mut edges: Vec<_> = m
            .edges
            .iter()
            .map(|&(s, l, t)| (s as usize, Some(l), t as usize))
            .collect();
        for s in 0..n {
            if mode == Mode::Tlc || !m.edges.iter().any(|e| e.0 as usize == s) {
                edges.push((s, None, s));
            }
        }
        let mut recurrent = vec![];
        for set in 1u32..1 << edges.len() {
            let used: Vec<_> = (0..edges.len())
                .filter(|k| set >> k & 1 == 1)
                .map(|k| edges[k])
                .collect();
            let nodes = used.iter().fold(0u32, |a, e| a | 1 << e.0 | 1 << e.2);
            let connected = (0..n).filter(|s| nodes >> s & 1 == 1).all(|s| {
                let mut seen = 1u32 << s;
                for _ in 0..n {
                    for e in &used {
                        if seen >> e.0 & 1 == 1 {
                            seen |= 1 << e.2;
                        }
                    }
                }
                seen == nodes
            });
            let fair = classes.iter().all(|&(strong, label, mask)| {
                let taken = used.iter().any(|e| e.1 == Some(label));
                let enabled = |s: usize| match mask {
                    Some(m) => m >> s & 1 == 1,
                    None => edges.iter().any(|e| e.0 == s && e.1 == Some(label)),
                };
                let mut members = (0..n).filter(|s| nodes >> s & 1 == 1);
                taken
                    || if strong {
                        !members.any(enabled)
                    } else {
                        !members.all(enabled)
                    }
            });
            if connected && fair && !recurrent.contains(&nodes) {
                recurrent.push(nodes);
            }
        }
        Self {
            n,
            edges,
            recurrent,
        }
    }
    /// Least set containing goal and closed under predecessors in the guard
    fn until(&self, guard: u32, goal: u32) -> u32 {
        let mut set = goal;
        for _ in 0..self.n {
            for e in &self.edges {
                if set >> e.2 & 1 == 1 && guard >> e.0 & 1 == 1 {
                    set |= 1 << e.0;
                }
            }
        }
        set
    }
    fn reaching(&self, guard: u32, test: impl Fn(u32) -> bool) -> u32 {
        let goal = self
            .recurrent
            .iter()
            .filter(|&&c| test(c))
            .fold(0, |a, c| a | c);
        self.until(guard, goal)
    }
    fn eval(&self, f: &Tree) -> u32 {
        let all = (1u32 << self.n) - 1;
        let fair = self.reaching(all, |_| true);
        match f {
            Tree::At(s) => 1 << s & all,
            Tree::Not(p) => all & !self.eval(p),
            Tree::And(p, q) => self.eval(p) & self.eval(q),
            Tree::Exists(path) => match &**path {
                Path::Next(p) => {
                    let p = self.eval(p) & fair;
                    self.edges
                        .iter()
                        .filter(|e| p >> e.2 & 1 == 1)
                        .fold(0, |a, e| a | 1 << e.0)
                }
                Path::Until(p, q) => self.until(self.eval(p), self.eval(q) & fair),
                Path::Always(p) => {
                    let p = self.eval(p);
                    self.reaching(p, |c| c & !p == 0)
                }
                Path::Recur(p, q, r) => {
                    let (p, q, r) = (self.eval(p), self.eval(q), self.eval(r));
                    self.reaching(all, |c| c & p != 0 && c & q != 0 && c & !r == 0)
                }
                Path::Respond(p, q) => {
                    let (p, q) = (self.eval(p), self.eval(q));
                    self.reaching(all, |c| c & p == 0 || c & q != 0)
                }
            },
        }
    }
}
enum Tree {
    At(u8),
    Not(Box<Tree>),
    And(Box<Tree>, Box<Tree>),
    Exists(Box<Path>),
}
enum Path {
    Next(Tree),
    Until(Tree, Tree),
    Always(Tree),
    /// GF p and GF q and FG r
    Recur(Tree, Tree, Tree),
    /// GF p implies GF q
    Respond(Tree, Tree),
}
impl Tree {
    fn random(r: &mut Rng, depth: u64) -> Self {
        let sub = |r: &mut Rng| Self::random(r, depth - 1);
        if depth == 0 {
            return Self::At(r.below(4) as u8);
        }
        match r.below(8) {
            0 => Self::At(r.below(4) as u8),
            1 | 2 => Self::Not(sub(r).into()),
            3 => Self::And(sub(r).into(), sub(r).into()),
            _ => Self::Exists(
                match r.below(5) {
                    0 => Path::Next(sub(r)),
                    1 => Path::Until(sub(r), sub(r)),
                    2 => Path::Always(sub(r)),
                    3 => Path::Recur(sub(r), sub(r), sub(r)),
                    _ => Path::Respond(sub(r), sub(r)),
                }
                .into(),
            ),
        }
    }
    fn build(&self) -> Star {
        match self {
            Self::At(s) => at(*s),
            Self::Not(p) => !p.build(),
            Self::And(p, q) => p.build().and(q.build()),
            Self::Exists(path) => path.build().exists(),
        }
    }
}
impl Path {
    fn build(&self) -> Star {
        let often = |p: &Tree| p.build().eventually().always();
        match self {
            Self::Next(p) => p.build().next(),
            Self::Until(p, q) => p.build().until(q.build()),
            Self::Always(p) => p.build().always(),
            Self::Recur(p, q, r) => often(p).and(often(q)).and(r.build().always().eventually()),
            Self::Respond(p, q) => often(p).implies(often(q)),
        }
    }
}

#[test]
fn nested_formulas_match_recurrent_set_oracle() {
    let mut r = Rng(0x5eed_1e55);
    let (mut paths, mut absent, mut infeasible) = (0, 0, 0);
    for case in 0..6000 {
        let (m, mode, classes) = random_case(&mut r);
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let fs = fairness(&classes);
        let oracle = Oracle::new(&m, mode, &classes);
        let path = match Tree::Exists(
            match r.below(3) {
                0 => Path::Until(Tree::random(&mut r, 2), Tree::random(&mut r, 2)),
                1 => Path::Always(Tree::random(&mut r, 2)),
                _ => Path::Recur(
                    Tree::random(&mut r, 1),
                    Tree::random(&mut r, 2),
                    Tree::random(&mut r, 1),
                ),
            }
            .into(),
        ) {
            t @ Tree::Exists(_) => t,
            _ => unreachable!(),
        };
        let expected = oracle.eval(&path);
        let f = path.build();
        let actual = g.fair_ctl_star_labels(&f, &fs).unwrap();
        let kernel = g.kernel_ctl_star_labels(&f, &fs).unwrap();
        assert_eq!(actual, kernel, "kernel mismatch on case {case}");
        assert_eq!(g.audited_ctl_star_labels(&f, &fs).unwrap(), actual);
        for (i, &s) in g.states().iter().enumerate() {
            let context = || format!("case {case} state {s} {m:?} {mode:?} {classes:?}");
            assert_eq!(actual[i], expected >> s & 1 == 1, "{}", context());
            // Every positive label has a path. Every negative label has none.
            let Tree::Exists(p) = &path else { panic!() };
            match g.ctl_star_witness(&p.build(), &fs, i).unwrap() {
                None => {
                    absent += 1;
                    assert!(!actual[i], "{}", context())
                }
                Some(w) => {
                    paths += 1;
                    assert!(actual[i], "{}", context());
                    assert!(g.replay(&w.trace) && g.fair(&w.trace, &fs));
                    let steps = [&w.trace.prefix[..], &w.trace.cycle].concat();
                    assert_eq!(steps[w.from].0, i);
                }
            }
        }
        // The root check must agree with the labels, or report infeasibility.
        let all = (1u32 << oracle.n) - 1;
        let fair = oracle.reaching(all, |_| true);
        for (f, truth) in [(f.clone(), expected), (!f, all & !expected)] {
            match g.check_fair_ctl_star(&f, &fs) {
                Verdict::Verified => assert_eq!((truth, fair), (all, all)),
                Verdict::Violated(t) => {
                    let s = g.states()[t.start];
                    assert!(truth >> s & 1 == 0 && fair >> s & 1 == 1);
                }
                Verdict::Inconclusive(Reason::NoFairBehavior) => {
                    infeasible += 1;
                    assert!(fair != all && fair & !truth == 0)
                }
                v => panic!("{v:?}"),
            }
        }
    }
    // Guard against a generator that stops exercising either answer.
    assert!(
        paths > 5000 && absent > 2000 && infeasible > 100,
        "{paths} {absent} {infeasible}"
    );
}

#[test]
fn single_quantifiers_match_fair_ltl_backend() {
    type Linear = Formula<u8, (u8, u8)>;
    fn random(r: &mut Rng, depth: u64) -> (Linear, Star) {
        if depth == 0 || r.below(6) == 0 {
            let s = r.below(4) as u8;
            return (Formula::state("at", move |&v| v == s), at(s));
        }
        let (a, x) = random(r, depth - 1);
        let (b, y) = random(r, depth - 1);
        match r.below(7) {
            0 => (!a, !x),
            1 => (a.and(b), x.and(y)),
            2 => (a.or(b), x.or(y)),
            3 => (a.next(), x.next()),
            4 => (a.until(b), x.until(y)),
            5 => (a.release(b), x.release(y)),
            _ => (a.eventually().always(), x.eventually().always()),
        }
    }
    let mut r = Rng(0xfa1f);
    let (mut holds, mut fails) = (0, 0);
    for case in 0..4000 {
        let (m, mode, classes) = random_case(&mut r);
        let fs = fairness(&classes);
        let (linear, star) = random(&mut r, 3);
        // Reachable parts differ, so check each root on its own graph.
        for s in m.init.clone() {
            let m = Net {
                init: vec![s],
                ..m.clone()
            };
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            let expected = g.check(&linear, &fs);
            let actual = g.check_fair_ctl_star(&star.clone().forall(), &fs);
            match (&expected, &actual) {
                (Verdict::Verified, Verdict::Verified) => holds += 1,
                (Verdict::Violated(_), Verdict::Violated(t)) => {
                    // Full evidence, judged by code that knows neither product.
                    assert!(g.fair(t, &fs) && g.replay(t));
                    assert_eq!(g.holds(t, &linear), Some(false));
                    fails += 1
                }
                _ => assert_eq!(expected, actual, "case {case} {m:?} {classes:?}"),
            }
        }
    }
    assert!(holds > 1500 && fails > 1500, "{holds} {fails}");
}

#[test]
fn removing_nodes_for_one_strong_class_exposes_another() {
    // The full cycle enables class 0 at 1 and class 1 at 2 without taking
    // them. Both must go before the loop at 0 is found to be fair.
    let m = Net {
        init: vec![0],
        edges: vec![
            (0, 9, 0),
            (0, 9, 1),
            (1, 9, 0),
            (1, 9, 2),
            (2, 9, 1),
            (1, 0, 3),
            (2, 1, 3),
        ],
    };
    let g = graph(&m);
    let fs = [taking(0, true), taking(1, true)];
    let stay = (!at(3)).always();
    let w = g.ctl_star_witness(&stay, &fs, 0).unwrap().unwrap();
    assert_eq!(w.trace.cycle, [(0, 0)]);
    let visit = stay.clone().and(at(1).eventually().always());
    assert_eq!(g.ctl_star_witness(&visit, &fs, 0).unwrap(), None);
    assert!(g.ctl_star_witness(&visit, &[], 0).unwrap().is_some());
    // Passing through an enabling state finitely often remains allowed.
    let pass = stay.and(at(2).eventually());
    assert!(g.ctl_star_witness(&pass, &fs, 0).unwrap().is_some());
}

#[test]
fn nested_witness_starts_at_the_requested_state() {
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 1), (1, 1, 2), (2, 0, 1), (1, 2, 3)],
    };
    let g = graph(&m);
    let goal = at(2).eventually().always();
    let w = g.ctl_star_witness(&goal, &[], 1).unwrap().unwrap();
    assert_eq!((w.trace.start, w.from), (0, 1));
    assert!(g.replay(&w.trace));
    assert_eq!(g.ctl_star_witness(&goal, &[], 3).unwrap(), None);
    assert!(matches!(
        g.ctl_star_witness(&goal, &[], 4),
        Err(Reason::Invalid(_))
    ));
}

#[test]
fn evidence_comes_from_the_operand_that_fails() {
    // From 0, commit forever to 1 or to 2.
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 1), (0, 1, 2), (1, 0, 1), (2, 1, 2)],
    };
    let g = graph(&m);
    let holds = (!at(3)).always().forall();
    let fails = at(1).eventually().forall();
    let absent = at(3).eventually().exists();
    let present = at(2).eventually().exists();
    let avoids_1 = |f: &Star| {
        let Verdict::Violated(t) = g.check_fair_ctl_star(f, &[]) else {
            panic!("not violated")
        };
        assert!(g.replay(&t));
        // Only the path through 2 refutes any of these.
        assert_eq!((t.prefix[0], t.cycle), ((0, 1), vec![(2, 0)]));
    };
    for (p, q) in [(&holds, &fails), (&fails, &holds)] {
        avoids_1(&p.clone().and(q.clone()));
    }
    for (p, q) in [(&absent, &present), (&present, &absent)] {
        avoids_1(&!p.clone().or(q.clone()));
    }
    // No path explains the first operand. The second has one.
    avoids_1(&absent.and(fails));
}

#[test]
fn unfair_check_keeps_identifying_only_the_state() {
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 0), (0, 0, 1)],
    };
    let g = graph(&m);
    let f = at(1).eventually().forall();
    assert!(matches!(
        g.check_ctl_star(&f),
        Verdict::Violated(t) if t.prefix.is_empty() && t.cycle.is_empty()
    ));
    assert!(matches!(
        g.check_fair_ctl_star(&f, &[]),
        Verdict::Violated(t) if t.cycle == [(0, 0)]
    ));
}

#[test]
fn infeasible_assumptions_never_certify() {
    let m = Net {
        init: vec![0, 1],
        edges: vec![(0, 0, 0), (1, 1, 1)],
    };
    let g = graph(&m);
    // Always enabled, never taken from 0.
    let fs = [taking(1, false).enabled(|_| true)];
    let f = at(1).always().forall();
    assert_eq!(g.fair_ctl_star_labels(&f, &fs).unwrap(), [true, true]);
    assert_eq!(
        g.check_fair_ctl_star(&f, &fs),
        Verdict::Inconclusive(Reason::NoFairBehavior)
    );
    assert_eq!(
        g.check_kernel_ctl_star(&f, &fs),
        Verdict::Inconclusive(Reason::NoFairBehavior)
    );
    assert!(matches!(
        g.check_kernel_ctl_star(&at(0).eventually().forall(), &fs),
        Verdict::Violated(t) if t.start == 1
    ));
    assert_eq!(
        g.check_audited_ctl_star(&f, &fs),
        Verdict::Inconclusive(Reason::NoFairBehavior)
    );
    assert!(matches!(
        g.check_audited_ctl_star(&at(0).eventually().forall(), &fs),
        Verdict::Violated(t) if t.start == 1
    ));
    // A genuine failure from the other root is still reported.
    assert!(matches!(
        g.check_fair_ctl_star(&at(0).eventually().forall(), &fs),
        Verdict::Violated(t) if t.start == 1 && t.cycle == [(1, 0)]
    ));
}

#[test]
fn budgets_and_cancellation_are_inconclusive() {
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 1), (1, 0, 0)],
    };
    let fs = [taking(0, true)];
    for limits in [
        Limits {
            product_nodes: Some(1),
            ..Default::default()
        },
        Limits {
            product_edges: Some(1),
            ..Default::default()
        },
    ] {
        let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
        assert_eq!(
            g.check_fair_ctl_star(&at(1).eventually().forall(), &fs),
            Verdict::Inconclusive(Reason::Product)
        );
        assert_eq!(
            g.check_audited_ctl_star(&at(1).eventually().forall(), &fs),
            Verdict::Inconclusive(Reason::Product)
        );
        assert_eq!(
            g.ctl_star_witness(&at(1).eventually(), &fs, 0),
            Err(Reason::Product)
        );
    }
}

#[test]
fn replay_nested_evidence_and_reject_edits() {
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 0), (0, 1, 1), (1, 1, 1)],
    };
    let g = graph(&m);
    let fs = [taking(1, false)];
    let f = at(1).eventually().exists().always().forall();
    let cert = g.ctl_star_certificate(&f, &fs).unwrap();
    let bytes = serde_json::to_vec(&cert).unwrap();
    let copy = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(g.validate_ctl_star(&f, &fs, copy), Ok(Verdict::Verified));
    assert_eq!(cert.rows.len(), 3);
    assert_eq!(cert.rows[0].len(), 2);
    assert!(cert.rows[1].is_empty());
    assert_eq!(cert.rows[2].len(), 2);
    for edit in 0..9 {
        let mut c = cert.clone();
        match edit {
            0 => c.labels[0] = false,
            1 => c.feasible[0] = false,
            2 => c.rows[0][0].cycle.clear(),
            3 => c.rows[0][0].cycle[0].1 = usize::MAX,
            4 => c.rows[0][0].start = usize::MAX,
            5 => c.rows[0].clear(),
            6 => c.rows.push(Vec::new()),
            7 => c.rows.truncate(1),
            _ => c.rows[0].push(cert.rows[0][0].clone()),
        }
        assert!(matches!(
            g.validate_ctl_star(&f, &fs, c),
            Err(Reason::Invalid(_))
        ));
    }
    assert!(g.validate_ctl_star(&f, &[], cert).is_err());
}

#[test]
fn compare_branching_certificates_with_shared_search() {
    let mut r = Rng(103);
    for _ in 0..512 {
        let (m, mode, classes) = random_case(&mut r);
        let g = Graph::explore(&m, mode, Limits::default()).unwrap();
        let fs = fairness(&classes);
        let f = Tree::random(&mut r, 3).build();
        let cert = g.ctl_star_certificate(&f, &fs).unwrap();
        assert_eq!(cert.labels, g.fair_ctl_star_labels(&f, &fs).unwrap());
        let checked = g.validate_ctl_star(&f, &fs, cert).unwrap();
        assert_eq!(checked, g.check_kernel_ctl_star(&f, &fs));
        assert_eq!(checked, g.check_audited_ctl_star(&f, &fs));
        match (checked, g.check_fair_ctl_star(&f, &fs)) {
            (Verdict::Violated(a), Verdict::Violated(b)) => assert_eq!(a.start, b.start),
            (a, b) => assert_eq!(a, b),
        }
    }
}

/// cargo test --release --features temporal --test fair_ctl_star -- --ignored --nocapture
#[test]
#[ignore = "timing experiment"]
fn branching_costs() {
    fn median(mut run: impl FnMut()) -> u128 {
        let mut times = [0; 5];
        for time in &mut times {
            let start = std::time::Instant::now();
            run();
            *time = start.elapsed().as_nanos();
        }
        times.sort();
        times[2]
    }
    println!("states,shared_ns,kernel_ns,generate_ns,validate_ns,bytes");
    for n in [8u8, 32, 128] {
        let m = Net {
            init: vec![0],
            edges: (0..n)
                .flat_map(|s| [(s, 0, s), (s, 1, (s + 1) % n)])
                .collect(),
        };
        let g = graph(&m);
        let fs = [taking(1, false)];
        let f = at(n - 1).eventually().forall().always().exists();
        let cert = g.ctl_star_certificate(&f, &fs).unwrap();
        let size = serde_json::to_vec(&cert).unwrap().len();
        let shared = median(|| assert_eq!(g.check_fair_ctl_star(&f, &fs), Verdict::Verified));
        let kernel = median(|| assert_eq!(g.check_kernel_ctl_star(&f, &fs), Verdict::Verified));
        let generate = median(|| assert_eq!(g.ctl_star_certificate(&f, &fs).unwrap(), cert));
        let validate = median(|| {
            let answer = g.validate_ctl_star(&f, &fs, cert.clone()).unwrap();
            assert_eq!(answer, Verdict::Verified);
        });
        println!("{n},{shared},{kernel},{generate},{validate},{size}");
    }
}

#[test]
fn certificate_limits_do_not_become_negative_labels() {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 1), (1, 0, 0)],
    };
    let f = at(2).eventually().exists();
    let cert = graph(&m).ctl_star_certificate(&f, &[]).unwrap();
    assert_eq!(cert.labels, [false, false]);
    let cancel = Arc::new(AtomicBool::new(false));
    let limits = Limits {
        product_nodes: Some(0),
        cancel: Some(cancel.clone()),
        ..Default::default()
    };
    let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
    assert_eq!(g.ctl_star_certificate(&f, &[]), Err(Reason::Product));
    assert_eq!(
        g.validate_ctl_star(&f, &[], cert.clone()),
        Err(Reason::Product)
    );
    cancel.store(true, Ordering::SeqCst);
    assert_eq!(g.validate_ctl_star(&f, &[], cert), Err(Reason::Cancelled));
    assert_eq!(
        g.check_kernel_ctl_star(&f, &[]),
        Verdict::Inconclusive(Reason::Cancelled)
    );
}

#[test]
fn cancellation_during_last_atom_prevents_a_verdict() {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    let m = Net {
        init: vec![0],
        edges: vec![],
    };
    let flag = Arc::new(AtomicBool::new(false));
    let limits = Limits {
        cancel: Some(flag.clone()),
        ..Default::default()
    };
    let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
    let cancel = flag.clone();
    let f = Star::state("last", move |_| {
        cancel.store(true, Ordering::SeqCst);
        true
    });
    assert_eq!(
        g.check_kernel_ctl_star(&f, &[]),
        Verdict::Inconclusive(Reason::Cancelled)
    );
    flag.store(false, Ordering::SeqCst);
    assert_eq!(g.kernel_ctl_star_labels(&f, &[]), Err(Reason::Cancelled));
    flag.store(false, Ordering::SeqCst);
    assert_eq!(g.ctl_star_certificate(&f, &[]), Err(Reason::Cancelled));
}

#[test]
fn audit_rejects_hidden_nested_and_feasibility_disagreements() {
    use std::sync::atomic::{AtomicBool, Ordering};

    // Inject a fault: enable a never-taken class in just one backend.
    // Actual callers must supply pure predicates.
    let inconsistent = || {
        let first = AtomicBool::new(true);
        [taking(1, false).enabled(move |_| first.swap(false, Ordering::SeqCst))]
    };
    let m = Net {
        init: vec![0],
        edges: vec![(0, 0, 0)],
    };
    let g = graph(&m);
    let yes = Star::constant(true);
    let inner = yes.clone().eventually().exists();
    let masked = yes.clone().or(inner.always().exists());
    assert!(matches!(
        g.audited_ctl_star_labels(&masked, &inconsistent()),
        Err(Reason::Internal(_))
    ));
    // No quantifier in the query. Only the separate feasibility row differs.
    assert!(matches!(
        g.check_audited_ctl_star(&yes, &inconsistent()),
        Verdict::Inconclusive(Reason::Internal(_))
    ));
}

#[test]
fn root_verdict_prioritizes_first_feasible_failure_in_every_order() {
    // Each root has independent feasibility and truth bits. Include false
    // labels at infeasible roots and multiple simultaneous failures.
    let fs = [taking(1, false).enabled(|_| true)];
    for feasible in 0u8..8 {
        let m = Net {
            init: vec![2, 0, 1],
            edges: (0..3).map(|s| (s, (feasible >> s) & 1, s)).collect(),
        };
        let g = graph(&m);
        for labels in 0u8..8 {
            let f = Star::state("label", move |&s| labels & (1 << s) != 0);
            let failure = g
                .initial()
                .iter()
                .copied()
                .find(|&i| feasible & !labels & (1 << g.states()[i]) != 0);
            for answer in [
                g.check_kernel_ctl_star(&f, &fs),
                g.check_audited_ctl_star(&f, &fs),
            ] {
                match failure {
                    Some(i) => assert!(matches!(answer, Verdict::Violated(t) if t.start == i)),
                    None if feasible == 7 => assert_eq!(answer, Verdict::Verified),
                    None => assert_eq!(answer, Verdict::Inconclusive(Reason::NoFairBehavior)),
                }
            }
        }
    }
}
