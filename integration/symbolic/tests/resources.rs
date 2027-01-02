use srtl_symbolic::{
    Backend, Options, Verdict, induction::Answer, resources::Resources, workloads,
};
use std::{path::Path, time::Duration};

#[test]
fn resource_boundaries_and_failed_solver_fallback() {
    let p = workloads::build("raft", 512, false).unwrap();
    let mut opt = Options {
        backend: Backend::Auto,
        manyan: Some("/missing/manyan".into()),
        z3: None,
        timeout: Duration::from_secs(2),
    };
    for (cpus, available_mib, expected) in [
        (0, 200, "bounded"),
        (2, 47, "bounded"),
        (1, 96, "sequential"),
        (2, 48, "sequential"),
        (2, 95, "sequential"),
        (2, 96, "race"),
    ] {
        let (answer, why) = p.with_resources(
            2,
            &opt,
            Some(Path::new("/missing/spock")),
            Resources {
                cpus,
                available_mib,
            },
        );
        assert!(why.starts_with(expected), "{why}");
        assert!(matches!(answer,Answer::Bounded(o) if o.verdict==Verdict::SafeThrough(2)));
    }
    opt.backend = Backend::Bfs;
    let (_, why) = p.with_resources(
        2,
        &opt,
        Some(Path::new("/missing/spock")),
        Resources {
            cpus: 4,
            available_mib: 128,
        },
    );
    assert_eq!(why, "skip");
}

#[test]
fn probe_precedes_workers() {
    let p = workloads::build("raft", 2048, true).unwrap();
    let (answer, why) = p.with_resources(
        6,
        &Options::default(),
        Some(Path::new("/missing/spock")),
        Resources {
            cpus: 2,
            available_mib: 100,
        },
    );
    assert_eq!(why, "probe");
    assert!(matches!(answer,Answer::Bounded(o) if matches!(o.verdict,Verdict::Violation(_))));
}

#[cfg(unix)]
#[test]
fn bounded_winner_cancels_slow_prover() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let slow = dir.path().join("slow");
    std::fs::write(&slow, "#!/bin/sh\nexec sleep 20\n").unwrap();
    std::fs::set_permissions(&slow, std::fs::Permissions::from_mode(0o755)).unwrap();
    // Keep the wide alphabet that triggers the race, but only one reachable
    // state so even debug BFS can win before the 250 ms induction timeout.
    let p = srtl_symbolic::Problem {
        initial: vec![0],
        choices: 512,
        next: vec![srtl_symbolic::Expr::State(0)],
        bad: srtl_symbolic::Expr::State(0),
    };
    let opt = Options {
        backend: Backend::Auto,
        manyan: Some("/missing".into()),
        z3: None,
        timeout: Duration::from_secs(4),
    };
    let (answer, why) = p.with_resources(
        2,
        &opt,
        Some(&slow),
        Resources {
            cpus: 2,
            available_mib: 96,
        },
    );
    assert_eq!(why, "race");
    assert!(matches!(answer,Answer::Bounded(o) if o.verdict==Verdict::SafeThrough(2)));
}
