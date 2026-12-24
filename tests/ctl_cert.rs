#![cfg(feature = "temporal")]
mod common;
use common::Net;
use stateright::temporal::*;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

fn atom(mask: u8) -> Ctl<u8> {
    Ctl::state("shared name", move |&s: &u8| mask & (1u8 << s) != 0)
}

#[test]
fn all_three_state_graphs_and_both_completion_modes() {
    let p = atom(2);
    let q = atom(4);
    let queries = [
        p.clone().ef().ag(),
        p.clone().af().eg(),
        p.clone().ex().eu(q.clone().ax()),
        q.clone().au(p.clone().eg()),
        p.clone().or(!q.clone()).and(p.clone().ag()),
    ];
    for mask in 0..512 {
        let edges = (0..9)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i / 3, i % 3))
            .collect();
        let m = Net(vec![0, 1, 2], edges, None);
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            for f in &queries {
                let cert = g.ctl_certificate(f).unwrap();
                let problem = g.ctl_problem(f).unwrap();
                let labels = problem.validate(&cert).unwrap();
                assert_eq!(labels, g.ctl_labels(f).unwrap());
                let star = f.as_ctl_star().unwrap();
                assert_eq!(labels, g.kernel_ctl_star_labels(&star, &[]).unwrap());
                assert_eq!(labels, g.ctl_star_labels(&star).unwrap());
                let holds = problem.satisfies(&cert).unwrap();
                assert_eq!(holds, g.check_ctl(f) == Verdict::Verified);
            }
        }
    }
}

#[test]
fn reject_circular_membership_and_omitted_membership() {
    let m = Net(vec![0, 1, 2], vec![(0, 0), (1, 2), (1, 2)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    for f in [atom(4).ef(), atom(4).af()] {
        let problem = g.ctl_problem(&f).unwrap();
        let cert = g.ctl_certificate(&f).unwrap();
        assert_eq!(problem.validate(&cert).unwrap(), [false, true, true]);
        assert!(!problem.satisfies(&cert).unwrap());
        assert!(
            problem
                .lean_source(&cert)
                .unwrap()
                .contains("theorem violated")
        );
        // A naive fixed-point equality would accept the self-loop.
        let mut bad = cert.clone();
        let row = bad.rows.last_mut().unwrap();
        row.labels[0] = true;
        row.ranks[0] = 1;
        assert!(problem.validate(&bad).is_err());
        let mut bad = cert.clone();
        let row = bad.rows.last_mut().unwrap();
        row.labels[1] = false;
        row.ranks[1] = 0;
        assert!(problem.validate(&bad).is_err());
        let mut bad = cert;
        bad.rows.last_mut().unwrap().ranks[1] = 0;
        assert!(problem.validate(&bad).is_err());
    }
}

#[test]
fn serialized_evidence_is_checked_against_separate_inputs() {
    let m = Net(vec![0], vec![(0, 1)], None);
    let g = Graph::explore(&m, Mode::Terminal, Limits::default()).unwrap();
    let f = atom(2).af();
    let problem = g.ctl_problem(&f).unwrap();
    let cert = g.ctl_certificate(&f).unwrap();
    let wire = serde_json::to_vec(&cert).unwrap();
    let restored: CtlCertificate = serde_json::from_slice(&wire).unwrap();
    assert_eq!(restored, cert);
    assert!(problem.satisfies(&restored).unwrap());
    let other = Graph::explore(&m, Mode::Tlc, Limits::default()).unwrap();
    assert!(other.ctl_problem(&f).unwrap().validate(&cert).is_err());
    assert!(
        g.ctl_problem(&atom(1).af())
            .unwrap()
            .validate(&cert)
            .is_err()
    );
    for i in 0..cert.rows.len() {
        let mut bad = cert.clone();
        bad.rows[i].labels[0] ^= true;
        assert!(problem.validate(&bad).is_err());
        let mut bad = cert.clone();
        bad.rows[i].labels.pop();
        assert!(problem.validate(&bad).is_err());
        let mut bad = cert.clone();
        bad.rows[i].ranks.push(usize::MAX);
        assert!(problem.validate(&bad).is_err());
    }
    let mut bad = cert.clone();
    bad.rows.pop();
    assert!(problem.validate(&bad).is_err());
    let wire = serde_json::to_value(&problem).unwrap();
    for (key, value) in [
        ("roots", serde_json::json!([2])),
        ("edges", serde_json::json!([[1], []])),
        ("edges", serde_json::json!([[2], [1]])),
        (
            "nodes",
            serde_json::json!([{"Not": 0}, {"Not": 0}, {"Not": 1}]),
        ),
    ] {
        let mut tampered = wire.clone();
        tampered[key] = value;
        let invalid: CtlProblem = serde_json::from_value(tampered).unwrap();
        assert!(invalid.validate(&cert).is_err());
    }
}

#[test]
fn shared_subformulas_and_cancellation() {
    let cancel = Arc::new(AtomicBool::new(false));
    let limits = Limits {
        cancel: Some(cancel.clone()),
        ..Limits::default()
    };
    let m = Net(vec![0], vec![], None);
    let g = Graph::explore(&m, Mode::Terminal, limits).unwrap();
    let mut f = atom(1);
    for _ in 0..64 {
        f = f.clone().and(f);
    }
    let cert = g.ctl_certificate(&f).unwrap();
    assert_eq!(cert.rows.len(), 65);
    assert!(g.ctl_problem(&f).unwrap().satisfies(&cert).unwrap());
    cancel.store(true, Ordering::Relaxed);
    assert_eq!(g.ctl_problem(&f), Err(Reason::Cancelled));
    assert_eq!(g.ctl_certificate(&f), Err(Reason::Cancelled));
}
