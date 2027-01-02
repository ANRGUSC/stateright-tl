use srtl_symbolic::{Expr::*, Options, Problem, Verdict, induction::Answer, workloads};
use std::path::Path;

fn options() -> Options {
    Options {
        manyan: None,
        z3: None,
        ..Options::default()
    }
}

#[test]
fn missing_prover_falls_back() {
    let p = workloads::build("raft", 512, false).unwrap();
    let (a, r) = p.adaptive(2, &options(), Some(Path::new("/missing/spock")));
    assert_ne!(r, "skip");
    assert!(matches!(a,Answer::Bounded(o) if o.verdict==Verdict::SafeThrough(2)));
}

#[test]
fn real_proof_and_failed_induction() {
    let Some(bin) = std::env::var_os("SPOCK") else {
        return;
    };
    for m in ["raft", "reno"] {
        let p = workloads::build(m, 512, false).unwrap();
        assert!(matches!(
            p.adaptive(6, &options(), Some(Path::new(&bin))).0,
            Answer::Proved
        ));
    }
    // Only ACK 511 triggers the fault. The prefix probe cannot find it.
    let p = Problem {
        initial: vec![0],
        choices: 512,
        next: vec![Eq(Input.into(), Const(511).into())],
        bad: State(0),
    };
    let (a, r) = p.adaptive(2, &options(), Some(Path::new(&bin)));
    assert!(r.contains("failed"), "{r}");
    assert!(matches!(a,Answer::Bounded(o) if o.verdict==Verdict::Violation(vec![511])));
    // States 0 and 2 alternate. State 1 is unreachable but leads to 3.
    let p = Problem {
        initial: vec![0],
        choices: 512,
        next: vec![Ite(
            Eq(State(0).into(), Const(1).into()).into(),
            Const(3).into(),
            Ite(State(0).into(), Const(0).into(), Const(2).into()).into(),
        )],
        bad: Eq(State(0).into(), Const(3).into()),
    };
    let (a, r) = p.adaptive(2, &options(), Some(Path::new(&bin)));
    assert!(r.contains("failed"), "{r}");
    assert!(matches!(a,Answer::Bounded(o) if o.verdict==Verdict::SafeThrough(2)));
}
