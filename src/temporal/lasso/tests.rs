use super::*;
use query::{ATOM, MAX_TREE, NOT, Node, OR};

struct Two;
impl Model for Two {
    type State = bool;
    type Action = bool;
    fn init_states(&self) -> Vec<bool> {
        vec![false]
    }
    fn actions(&self, _: &bool, out: &mut Vec<bool>) {
        out.extend([false, true]);
    }
    fn next_state(&self, _: &bool, a: bool) -> Option<bool> {
        Some(a)
    }
}
type F = Formula<bool, bool>;

/// Lasso decides alone, feasibility included.
#[test]
#[ignore = "needs the Lasso worker"]
fn no_rust_search_runs_for_lasso() {
    let searches = || fair::SEARCHES.get();
    let g = Graph::explore(&Two, Mode::Tlc, Limits::default()).unwrap();
    let up = F::state("up", |s| *s);
    let rise = |strong| {
        let taken = |_: &bool, a: &bool, _: &bool| *a;
        [if strong {
            Fairness::strong("rise", taken)
        } else {
            Fairness::weak("rise", taken)
        }]
    };
    let never = [Fairness::weak("never", |_: &bool, _: &bool, _: &bool| false).enabled(|_| true)];
    let before = searches();
    let lasso = |p: &F, fs: &[_]| g.check_with_backend(p, fs, Backend::Lasso).verdict;
    assert_eq!(
        lasso(&up.clone().eventually(), &rise(false)),
        Verdict::Verified
    );
    assert_eq!(
        lasso(&up.clone().eventually(), &rise(true)),
        Verdict::Verified
    );
    let none = Verdict::Inconclusive(Reason::NoFairBehavior);
    assert_eq!(lasso(&up.clone().eventually(), &never), none);
    assert!(matches!(
        lasso(&up.clone().always(), &rise(true)),
        Verdict::Violated(_)
    ));
    assert_eq!(searches(), before);
    // The counter works.
    g.check_with_backend(&up.eventually(), &rise(true), Backend::Both);
    assert!(searches() > before);
}

#[test]
fn only_matching_conclusions_conclude() {
    let trace = |k| Trace {
        start: 0,
        prefix: vec![],
        cycle: vec![(0, k)],
    };
    use Verdict::*;
    let all = [
        Verified,
        Violated(trace(0)),
        Inconclusive(Reason::NoFairBehavior),
        Inconclusive(Reason::Timeout),
        Inconclusive(Reason::Internal("x".into())),
        // An LTL query never gives these.
        Unreachable,
        Witness(trace(0)),
    ];
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            let b = match b {
                Violated(_) => Violated(trace(1)),
                other => other.clone(),
            };
            let report = |v: &Verdict| EngineReport::new(v.clone());
            let (v, c) = combine(&report(a), &report(&b));
            if i == j && i < 3 {
                assert_eq!((&v, c), (a, Consensus::Agree));
            } else {
                assert!(matches!(&v, Inconclusive(r) if *r != Reason::NoFairBehavior));
                let expected = if i < 3 && j < 3 {
                    Consensus::Disagree
                } else {
                    Consensus::Incomplete
                };
                assert_eq!(c, expected, "{a:?} {b:?}");
            }
        }
    }
}

#[test]
fn shared_subformulas_are_sent_once_and_bounded() {
    let p = F::state("p", |s| *s);
    let shared = p.clone().or(!p.clone());
    let l = Lowered::new(&shared).ok().unwrap();
    assert_eq!(l.nodes, [Node(ATOM, 0, 0), Node(NOT, 0, 0), Node(OR, 0, 1)]);
    // Equal names, other predicates.
    let q = F::state("p", |s| !*s);
    assert_eq!(Lowered::new(&p.clone().and(q)).ok().unwrap().atoms.len(), 2);
    // Each level doubles the tree but adds one node.
    let double = |n| (0..n).fold(p.clone(), |f, _| f.clone().until(f));
    assert_eq!(Lowered::new(&double(10)).ok().unwrap().nodes.len(), 11);
    let refused = |f: &F| match Lowered::new(f) {
        Err(LassoFailure::Unsupported(m)) => m,
        _ => panic!("accepted"),
    };
    assert!(refused(&double(60)).contains(&MAX_TREE.to_string()));
    let deep = |n| (0..n).fold(p.clone(), |f, _| f.next());
    assert!(Lowered::new(&deep(256)).is_ok());
    assert!(refused(&deep(257)).contains("depth"));
    // The same subformula near the root and far below it.
    let low = deep(200);
    let both = low.clone().and((0..100).fold(low, |f, _| f.next()));
    assert!(refused(&both).contains("depth"));
}

/// A full cache is emptied except for the fairness classes, and the worker is told.
#[test]
fn old_columns_are_dropped() {
    let g = Graph::explore(&Two, Mode::Tlc, Limits::default()).unwrap();
    let fs = [Fairness::weak("rise", |_: &bool, a: &bool, _: &bool| *a)];
    let mut columns = Columns::default();
    let mut sent = query::Sent::default();
    let ids = Ids {
        session: 0,
        graph: 0,
        query: 0,
    };
    let mut frames = 0;
    let mut dropped = 0;
    for i in 0..5000 {
        let f = F::state("p", move |s| *s == (i % 2 == 0));
        let l = Lowered::new(&f).ok().unwrap();
        let nodes = columns.prepare(&g, &fs, &l, &Limits::default()).unwrap();
        // The new column comes last, after the two of the class.
        assert_eq!(nodes[0].1 as usize, columns.all.len() - 1);
        assert_eq!(columns.all.last().unwrap().bits, [1 + (i % 2 == 0) as u8]);
        let new = columns.unsent(ids, &mut sent);
        frames += new.len();
        dropped += new.iter().filter(|f| f[8] == 4).count();
        assert!(columns.all.len() < 4200);
    }
    assert_eq!((dropped, frames), (1, 2 + 5000 + 1));
}

/// `setup.sh` computes the digest with `cksum`.
#[test]
#[cfg(unix)]
fn the_digest_is_that_of_the_setup_script() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/integration/lasso-worker");
    let script = std::fs::read_to_string(format!("{dir}/setup.sh")).unwrap();
    let line = script.lines().find(|l| l.starts_with("digest=")).unwrap();
    let out = std::process::Command::new("sh")
        .args(["-c", &format!("{line}; printf %s \"$digest\"")])
        .current_dir(dir)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8(out.stdout).unwrap(), worker::digest());
    assert!(script.contains(&format!("lasso={LASSO_REVISION}")));
}

/// The command in a record gives the answers the session got.
#[test]
#[ignore = "needs the Lasso worker"]
fn a_record_reproduces_its_query() {
    let g = Graph::explore(&Two, Mode::Tlc, Limits::default()).unwrap();
    let fs = [Fairness::weak("rise", |_: &bool, a: &bool, _: &bool| *a)];
    let mut session = g
        .assuming(&fs)
        .with_backend(Backend::Both, LassoOptions::default());
    let p = F::state("up", |s| *s).always();
    let report = session.check(&p);
    let dir = std::env::temp_dir().join(format!("lasso-record-{}", std::process::id()));
    let path = session.save(&dir, &p, &report).unwrap();
    let info = session.warm_up().unwrap();
    let out = std::process::Command::new(info.executable)
        .stdin(std::fs::File::open(path.join("request.bin")).unwrap())
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(out.status.success() && out.stderr.is_empty());
    let mut rest = &out.stdout[..];
    let mut frames = vec![];
    while !rest.is_empty() {
        frames.push(worker::read_frame(&mut rest).unwrap());
    }
    // Ready, loaded, the property, a fair run.
    let kinds: Vec<_> = frames.iter().map(|f| f.0).collect();
    assert_eq!(kinds, [129, 130, 133, 133]);
    let trace = worker::answer(&frames[2].2).unwrap().trace;
    let Verdict::Violated(t) = report.lasso.unwrap().verdict else {
        panic!()
    };
    assert_eq!(trace, Some(t));
    assert!(worker::answer(&frames[3].2).unwrap().trace.is_some());
}
