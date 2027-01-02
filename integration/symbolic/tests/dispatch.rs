use srtl_symbolic::{Backend::*, Expr::*, Options, Problem, Verdict::*, workloads::build};
use std::time::Duration;

#[test]
fn adapters_agree_on_trigger_boundaries() {
    for (name, n, k) in [("raft", 8, 1), ("reno", 8, 2), ("ring", 8, 4)] {
        for backend in [Auto, Bfs, Z3, Manyan] {
            let opt = Options {
                backend,
                ..Options::default()
            };
            if (backend == Z3 && opt.z3.is_none()) || (backend == Manyan && opt.manyan.is_none()) {
                continue;
            }
            let p = build(name, n, true).unwrap();
            assert_eq!(p.check(k - 1, &opt).verdict, SafeThrough(k - 1));
            let r = p.check(k, &opt);
            let Violation(ref a) = r.verdict else {
                panic!("{name}: {r:?}")
            };
            assert_eq!(a.len(), k);
            assert_eq!(p.replay(a, k), r.verdict);
            assert_eq!(
                build(name, n, false).unwrap().check(k, &opt).verdict,
                SafeThrough(k)
            );
        }
    }
}

#[test]
fn availability_fallback_and_budget() {
    let p = build("raft", 512, false).unwrap();
    let mut o = Options {
        backend: Manyan,
        manyan: Some("/missing/sym-solver".into()),
        z3: None,
        timeout: Duration::from_secs(10),
    };
    assert!(matches!(p.check(2, &o).verdict, Unknown(_)));
    o.backend = Auto;
    let r = p.check(2, &o);
    assert_eq!(r.verdict, SafeThrough(2));
    assert_eq!(
        r.attempts.iter().map(|x| x.0).collect::<Vec<_>>(),
        vec![Manyan, Z3, Bfs]
    );
    if let Some(bin) = std::env::var_os("Z3") {
        o.z3 = Some(bin.into());
        let r = p.check(2, &o);
        assert_eq!(r.verdict, SafeThrough(2));
        assert_eq!(r.attempts.last().unwrap().0, Z3);
    }
    o.timeout = Duration::ZERO;
    assert!(matches!(p.check(4, &o).verdict, Unknown(_)));
}

#[test]
fn replay_and_domain_errors_fail_closed() {
    let mut p = build("raft", 8, true).unwrap();
    for seq in [&[8][..], &[0], &[1, 2, 3]] {
        assert!(matches!(p.replay(seq, 2), Unknown(_)))
    }
    assert_eq!(p.replay(&[4, 1], 2), Violation(vec![4]));
    p.bad = Const(1);
    assert_eq!(p.check(0, &Options::default()).verdict, Violation(vec![]));
    p.bad = Input;
    assert!(p.validate(1).is_err());
    let bad = [
        Div(Const(1).into(), 0),
        State(2),
        Sub(Const(0).into(), Input.into()),
        Mul(Const(i64::MAX as u64).into(), Const(3).into()),
    ];
    for x in bad {
        let p = Problem {
            initial: vec![0],
            next: vec![x],
            choices: 2,
            bad: Const(0),
        };
        assert!(matches!(
            p.check(1, &Options::default()).verdict,
            Unknown(_)
        ));
    }
}

#[test]
fn live_wide_domain_and_exact_horizon() {
    for backend in [Auto, Manyan, Z3] {
        let opt = Options {
            backend,
            ..Options::default()
        };
        if (backend == Z3 && opt.z3.is_none()) || (backend == Manyan && opt.manyan.is_none()) {
            continue;
        }
        let p = Problem {
            initial: vec![0],
            choices: 4096,
            next: vec![Add(State(0).into(), Input.into())],
            bad: Eq(State(0).into(), Const(8190).into()),
        };
        assert_eq!(p.check(1, &opt).verdict, SafeThrough(1));
        let r = p.check(2, &opt);
        assert_eq!(r.verdict, Violation(vec![4095, 4095]));
        if backend == Auto && opt.manyan.is_some() {
            assert_eq!(r.attempts.last().unwrap().0, Manyan);
        }
    }
}
