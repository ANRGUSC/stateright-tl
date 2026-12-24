//! What the Lasso backend makes of a worker that misbehaves. Needs no Lean.
//!
//! This binary is its own mock: started through a link named after a scenario, it plays a worker that speaks
//! the protocol, written here from its specification, and then fails in one particular way. No fault may
//! ever yield a verified property, nor a violation that does not check out.
#[cfg(not(all(feature = "temporal-lasso", unix)))]
fn main() {}
#[cfg(all(feature = "temporal-lasso", unix))]
fn main() {
    let name = std::env::args().next().unwrap();
    let name = std::path::Path::new(&name).file_name().unwrap();
    match name.to_str().unwrap().strip_prefix("mock-") {
        Some(scenario) => mock::run(scenario),
        None => tests::run(),
    }
}

#[cfg(all(feature = "temporal-lasso", unix))]
mod mock {
    use std::io::{Read, Write};
    use std::time::Duration;

    #[derive(Clone, Copy)]
    struct Head {
        kind: u8,
        ids: [u64; 3],
    }
    fn read() -> Option<(Head, Vec<u8>)> {
        let mut input = std::io::stdin().lock();
        let mut len = [0; 8];
        input.read_exact(&mut len).ok()?;
        let mut body = vec![0; u64::from_le_bytes(len) as usize];
        input.read_exact(&mut body).ok()?;
        let id = |i: usize| u64::from_le_bytes(body[i..i + 8].try_into().unwrap());
        let head = Head {
            kind: body[0],
            ids: [id(1), id(9), id(17)],
        };
        Some((head, body.split_off(25)))
    }
    fn frame(head: Head, kind: u8, payload: &[u8]) -> Vec<u8> {
        let mut out = (25 + payload.len() as u64).to_le_bytes().to_vec();
        out.push(kind);
        out.extend(head.ids.iter().flat_map(|n| n.to_le_bytes()));
        out.extend(payload);
        out
    }
    fn put(bytes: &[u8]) {
        let mut out = std::io::stdout().lock();
        // The client may already have given up.
        let _ = out.write_all(bytes).and_then(|_| out.flush());
    }
    fn hang() -> ! {
        std::thread::sleep(Duration::from_secs(600));
        std::process::exit(0)
    }
    fn answer(outcome: u8, prefix: &[(u32, u32)], cycle: &[(u32, u32)]) -> Vec<u8> {
        let mut b = vec![0; 16];
        b.push(outcome);
        for n in [0, prefix.len() as u64, cycle.len() as u64] {
            b.extend(n.to_le_bytes());
        }
        for (s, k) in prefix.iter().chain(cycle) {
            b.extend(s.to_le_bytes());
            b.extend(k.to_le_bytes());
        }
        b
    }

    pub fn run(scenario: &str) {
        let digest = std::env::var("MOCK_DIGEST").unwrap();
        let mut checks = 0;
        while let Some((head, payload)) = read() {
            match head.kind {
                1 => {
                    let (mut protocol, mut lasso, mut sources) =
                        (1u32, stateright::temporal::LASSO_REVISION, &*digest);
                    match scenario {
                        "silent" => hang(),
                        "mute" => return,
                        "crash-early" => {
                            eprintln!("error while loading shared libraries: libmock.so");
                            std::process::exit(127)
                        }
                        "protocol" => protocol = 2,
                        "stale" => sources = "1-1",
                        "other-lasso" => lasso = "0000000",
                        "chatty" => put(b"Hello! I am a worker, and this is not a frame at all.\n"),
                        _ => (),
                    }
                    let mut b = protocol.to_le_bytes().to_vec();
                    for s in [lasso, "4.36.0", sources, "mock"] {
                        b.extend((s.len() as u32).to_le_bytes());
                        b.extend(s.as_bytes());
                    }
                    put(&frame(head, 129, &b));
                }
                2 => {
                    let mut b = payload[..16].to_vec();
                    if scenario == "other-graph" {
                        b[0] += 1;
                    }
                    b.extend([0; 8]);
                    if scenario == "noisy" {
                        // More than any pipe holds.
                        eprintln!("{}", "x".repeat(1 << 20));
                    }
                    put(&frame(head, 130, &b));
                    if scenario == "deaf" {
                        hang()
                    }
                }
                5 => {
                    checks += 1;
                    let feasibility = payload[0] == 1;
                    let empty = answer(0, &[], &[]);
                    // The model alternates 0 → 1 → 0. Slot 1 of state 0 leads to the goal 2.
                    let good = answer(1, &[], &[(0, 0), (1, 0)]);
                    let ok = frame(head, 133, &empty);
                    let sized = |len: u64| [&len.to_le_bytes()[..], &ok[8..]].concat();
                    let other = |i: usize| {
                        let mut h = head;
                        h.ids[i] = h.ids[i].wrapping_sub(1);
                        frame(h, 133, &empty)
                    };
                    let bad =
                        |prefix: &[_], cycle: &[_]| frame(head, 133, &answer(1, prefix, cycle));
                    let out = match scenario {
                        "honest" | "verifies" => ok,
                        "violates" => frame(head, 133, &good),
                        // Say yes to the property, then no to fairness.
                        "infeasible" => ok,
                        "feasible" if feasibility => frame(head, 133, &good),
                        "feasible" => ok,
                        "unfair-run" if feasibility => bad(&[], &[(0, 2)]),
                        "unfair-run" => ok,
                        "hang" => hang(),
                        "exit" => return,
                        "crash" => {
                            eprintln!("INTERNAL PANIC: out of memory");
                            std::process::abort()
                        }
                        "error" => {
                            let m = b"no thanks";
                            frame(
                                head,
                                255,
                                &[&(m.len() as u32).to_le_bytes(), &m[..]].concat(),
                            )
                        }
                        "truncated" => {
                            put(&ok[..ok.len() - 5]);
                            return;
                        }
                        "truncated-header" => {
                            put(&ok[..20]);
                            return;
                        }
                        "oversized" => sized(1 << 62),
                        "undersized" => sized(3),
                        "long-claim" => {
                            put(&sized(1 << 29));
                            return;
                        }
                        "short-claim" => sized(30),
                        "trailing" => frame(head, 133, &[&empty[..], &[0]].concat()),
                        "stale-session" => other(0),
                        "stale-graph" => other(1),
                        "stale-query" => other(2),
                        // Answer now, and once more before the next question.
                        "one-shot" => {
                            put(&ok);
                            return;
                        }
                        "twice" => [ok.clone(), ok].concat(),
                        "wrong-kind" => frame(head, 130, &empty),
                        "unknown-outcome" => frame(head, 133, &answer(7, &[], &[])),
                        "verified-with-trace" => frame(head, 133, &answer(0, &[(0, 0)], &[])),
                        "huge-count" => {
                            let mut b = answer(1, &[], &[(0, 0), (1, 0)]);
                            b[25..33].copy_from_slice(&(u64::MAX / 8).to_le_bytes());
                            frame(head, 133, &b)
                        }
                        "no-trace" => bad(&[], &[]),
                        "no-cycle" => bad(&[(0, 0)], &[]),
                        "bad-state" => bad(&[], &[(4_000_000_000, 0)]),
                        "bad-slot" => bad(&[], &[(0, 9)]),
                        "bad-start" => bad(&[], &[(1, 0), (0, 0)]),
                        "bad-link" => bad(&[(0, 0)], &[(0, 0), (1, 0)]),
                        "open-cycle" => bad(&[], &[(0, 0)]),
                        "satisfying" => bad(&[(0, 1)], &[(2, 0)]),
                        "unfair" => bad(&[], &[(0, 2)]),
                        "chatter" => loop {
                            put(&ok);
                        },
                        "once" if checks > 1 => std::process::exit(3),
                        "once" => ok,
                        _ => ok,
                    };
                    put(&out);
                }
                _ => (),
            }
        }
    }
}

#[cfg(all(feature = "temporal-lasso", unix))]
mod tests {
    use stateright::{Model, temporal::*};
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    /// 0 → 1 → 0 with an exit 0 → 2, and a silent step everywhere.
    struct Flip;
    impl Model for Flip {
        type State = u8;
        type Action = u8;
        fn init_states(&self) -> Vec<u8> {
            vec![0]
        }
        fn actions(&self, s: &u8, out: &mut Vec<u8>) {
            out.extend([&[1, 2][..], &[0], &[]][*s as usize]);
        }
        fn next_state(&self, _: &u8, a: u8) -> Option<u8> {
            Some(a)
        }
    }
    type F = Formula<u8, u8>;
    type Test = fn(&Mocks);
    type Recognize = fn(&LassoFailure) -> bool;
    fn goal() -> F {
        F::state("goal", |s| *s == 2).eventually()
    }
    fn clock() -> [Fairness<u8, u8>; 1] {
        [Fairness::weak("clock", |_, _, _| true)]
    }

    /// A private directory with a link to this program for each scenario.
    struct Mocks(PathBuf);
    impl Mocks {
        fn path(&self, scenario: &str) -> PathBuf {
            let path = self.0.join(format!("mock-{scenario}"));
            if !path.exists() {
                std::os::unix::fs::symlink(std::env::current_exe().unwrap(), &path).unwrap();
            }
            path
        }
        fn options(&self, scenario: &str) -> LassoOptions {
            LassoOptions::default()
                .executable(self.path(scenario))
                .timeout(Duration::from_secs(20))
        }
    }
    impl Drop for Mocks {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn explore(limits: Limits) -> Graph<'static, Flip> {
        Graph::explore(&Flip, Mode::Tlc, limits).unwrap()
    }
    fn inconclusive(r: &BackendReport) -> LassoFailure {
        assert!(matches!(r.verdict, Verdict::Inconclusive(_)), "{r}");
        let lasso = r.lasso.as_ref().unwrap();
        assert!(matches!(lasso.verdict, Verdict::Inconclusive(_)));
        lasso.failure.clone().expect("a reason")
    }
    /// The processes this one has started and not reaped.
    fn children() -> usize {
        let me = std::process::id().to_string();
        let Ok(dir) = std::fs::read_dir("/proc") else {
            return 0;
        };
        dir.filter_map(|e| std::fs::read_to_string(e.ok()?.path().join("stat")).ok())
            .filter(|s| s[s.rfind(')').unwrap() + 2..].split(' ').nth(1) == Some(&me))
            .count()
    }

    pub fn run() {
        // Learn the digest from the refusal of a worker that lacks it.
        let mocks = Mocks(std::env::temp_dir().join(format!("lasso-mocks-{}", std::process::id())));
        std::fs::create_dir(&mocks.0).unwrap();
        // Safety: no other thread runs yet.
        unsafe { std::env::set_var("MOCK_DIGEST", "?") };
        let g = explore(Limits::default());
        let mut s = g
            .assuming(&[])
            .with_backend(Backend::Lasso, mocks.options("honest"));
        let LassoFailure::Incompatible(m) = s.warm_up().unwrap_err() else {
            panic!()
        };
        let digest = m.split('"').nth(3).unwrap();
        assert!(digest.split_once('-').is_some(), "{m}");
        drop(s);
        // Safety: the threads of the last session are at most reading a closed pipe.
        unsafe { std::env::set_var("MOCK_DIGEST", digest) };

        let tests: [(&str, Test); 8] = [
            ("faults are never conclusions", faults),
            ("handshake", handshake),
            ("discovery", discovery),
            ("verdict table", table),
            ("feasibility", feasibility),
            ("interruption", interruption),
            ("recovery", recovery),
            ("records", records),
        ];
        for (name, test) in tests {
            test(&mocks);
            assert_eq!(children(), 0, "{name} left a process behind");
            println!("ok {name}");
        }
    }

    fn faults(mocks: &Mocks) {
        use LassoFailure::*;
        let g = explore(Limits::default());
        let expected: [(&str, Recognize); 26] = [
            ("exit", |f| matches!(f, Exited(_))),
            (
                "crash",
                |f| matches!(f, Exited(m) if m.contains("out of memory")),
            ),
            ("truncated", |f| matches!(f, Exited(_))),
            ("truncated-header", |f| matches!(f, Exited(_))),
            ("long-claim", |f| matches!(f, Exited(_))),
            ("error", |f| matches!(f, Rejected(m) if m == "no thanks")),
            ("oversized", |f| matches!(f, Protocol(_))),
            ("undersized", |f| matches!(f, Protocol(_))),
            ("short-claim", |f| matches!(f, Protocol(_))),
            ("trailing", |f| matches!(f, Protocol(_))),
            ("stale-session", |f| matches!(f, Protocol(_))),
            ("stale-graph", |f| matches!(f, Protocol(_))),
            ("stale-query", |f| matches!(f, Protocol(_))),
            ("wrong-kind", |f| matches!(f, Protocol(_))),
            ("unknown-outcome", |f| matches!(f, Protocol(_))),
            ("verified-with-trace", |f| matches!(f, Protocol(_))),
            ("huge-count", |f| matches!(f, Protocol(_))),
            ("no-trace", |f| matches!(f, Protocol(_))),
            ("no-cycle", |f| matches!(f, InvalidTrace(_))),
            ("bad-state", |f| matches!(f, InvalidTrace(_))),
            ("bad-slot", |f| matches!(f, InvalidTrace(_))),
            ("bad-start", |f| matches!(f, InvalidTrace(_))),
            ("bad-link", |f| matches!(f, InvalidTrace(_))),
            ("open-cycle", |f| matches!(f, InvalidTrace(_))),
            (
                "satisfying",
                |f| matches!(f, InvalidTrace(m) if m.contains("satisfies")),
            ),
            (
                "unfair",
                |f| matches!(f, InvalidTrace(m) if m.contains("fairness")),
            ),
        ];
        for (scenario, recognize) in expected {
            // One property that holds and one that fails, so agreement by accident shows.
            for p in [goal(), F::constant(true)] {
                for backend in [Backend::Lasso, Backend::Both] {
                    let mut s = g
                        .assuming(&[])
                        .with_backend(backend, mocks.options(scenario));
                    let fs = clock();
                    let mut fair = g
                        .assuming(&fs)
                        .with_backend(backend, mocks.options(scenario));
                    let s = if scenario == "unfair" {
                        &mut fair
                    } else {
                        &mut s
                    };
                    let r = s.check(&p);
                    let f = inconclusive(&r);
                    assert!(recognize(&f), "{scenario}: {f:?}");
                    if backend == Backend::Both {
                        assert_eq!(r.consensus, Some(Consensus::Incomplete), "{scenario}");
                        let rust = r.rust.unwrap().verdict;
                        assert!(matches!(rust, Verdict::Verified | Verdict::Violated(_)));
                    }
                }
            }
        }
        // Only a correct trace makes a violation, and it is returned as Lasso gave it.
        let r = g
            .assuming(&[])
            .with_backend(Backend::Lasso, mocks.options("violates"))
            .check(&goal());
        assert_eq!(r.trace().unwrap().cycle, [(0, 0), (1, 0)]);
    }

    fn handshake(mocks: &Mocks) {
        use LassoFailure::*;
        let g = explore(Limits::default());
        let fail = |scenario: &str| {
            let mut s = g
                .assuming(&[])
                .with_backend(Backend::Lasso, mocks.options(scenario));
            inconclusive(&s.check(&F::constant(true)))
        };
        for scenario in ["protocol", "stale", "other-lasso"] {
            let f = fail(scenario);
            assert!(
                matches!(&f, Incompatible(m) if m.contains("setup.sh")),
                "{f}"
            );
        }
        let f = fail("crash-early");
        assert!(
            matches!(&f, Exited(m) if m.contains("127") && m.contains("libmock.so")),
            "{f}"
        );
        assert!(matches!(fail("mute"), Exited(_)));
        assert!(matches!(fail("chatty"), Protocol(_)));
        assert!(matches!(fail("other-graph"), Protocol(_)));
        // It fills stderr before it answers. Nobody may wait for anybody.
        let r = g
            .assuming(&[])
            .with_backend(Backend::Lasso, mocks.options("noisy"))
            .check(&F::constant(true));
        assert!(r.is_verified(), "{r}");
    }

    fn discovery(mocks: &Mocks) {
        let g = explore(Limits::default());
        let fail = |o: LassoOptions| {
            let mut s = g.assuming(&[]).with_backend(Backend::Lasso, o);
            inconclusive(&s.check(&F::constant(true))).to_string()
        };
        let none = mocks.0.join("does not exist");
        let m = fail(LassoOptions::default().executable(&none));
        assert!(
            m.contains("does not exist") && m.contains("setup.sh"),
            "{m}"
        );
        let text = mocks.0.join("not a program");
        std::fs::write(&text, "hello").unwrap();
        assert!(fail(LassoOptions::default().executable(&text)).contains("not a program"));
        // A bare name means a file here, never a program on the PATH.
        let m = fail(LassoOptions::default().executable("sh"));
        assert!(m.contains("not a file"), "{m}");
        // The variable comes before the installation. A bad value is an error, not a reason to look further.
        let var = |name: &str, value: Option<&Path>| {
            // Safety: no other thread touches the environment.
            unsafe {
                match value {
                    Some(v) => std::env::set_var(name, v),
                    None => std::env::remove_var(name),
                }
            }
        };
        let digest = std::env::var("MOCK_DIGEST").unwrap();
        let home = mocks.0.join("data dir");
        var("STATERIGHT_LASSO", None);
        var("XDG_DATA_HOME", Some(&home));
        assert!(fail(LassoOptions::default()).contains(&digest));
        let user = std::env::var_os("HOME").map(PathBuf::from);
        var("HOME", Some(&home));
        var("XDG_DATA_HOME", Some(Path::new("relative")));
        assert!(fail(LassoOptions::default()).contains(".local/share"));
        var("HOME", user.as_deref());
        var("XDG_DATA_HOME", Some(&home));
        std::fs::create_dir_all(home.join("stateright-lasso/1-1")).unwrap();
        assert!(fail(LassoOptions::default()).contains("other versions"));
        var("STATERIGHT_LASSO", Some(&none));
        assert!(fail(LassoOptions::default()).contains("STATERIGHT_LASSO names"));
        var("STATERIGHT_LASSO", Some(&mocks.path("honest")));
        let r = g.check_with_backend(&F::constant(true), &[], Backend::Lasso);
        assert!(r.is_verified(), "{r}");
        var("STATERIGHT_LASSO", None);
        var("XDG_DATA_HOME", None);
    }

    fn table(mocks: &Mocks) {
        let g = explore(Limits::default());
        let check = |scenario: &str, p: &F| {
            g.assuming(&[])
                .with_backend(Backend::Both, mocks.options(scenario))
                .check(p)
        };
        let yes = F::constant(true);
        let r = check("verifies", &yes);
        assert!(r.is_verified() && r.consensus == Some(Consensus::Agree));
        let r = check("violates", &goal());
        assert!(g.replay(r.trace().unwrap()) && r.consensus == Some(Consensus::Agree));
        // Lasso claims to have verified what Rust refutes.
        let r = check("verifies", &goal());
        assert_eq!(r.consensus, Some(Consensus::Disagree));
        assert!(
            matches!(&r.verdict, Verdict::Inconclusive(Reason::Internal(m)) if m.contains("disagree"))
        );
        assert_eq!(r.lasso.unwrap().verdict, Verdict::Verified);
        assert!(matches!(r.rust.unwrap().verdict, Verdict::Violated(_)));
        // The Rust engine alone never starts a worker.
        let r = g
            .assuming(&[])
            .with_backend(Backend::Rust, LassoOptions::default().executable("/nope"))
            .check(&goal());
        assert!(r.trace().is_some() && r.lasso.is_none() && r.consensus.is_none());
    }

    fn feasibility(mocks: &Mocks) {
        let g = explore(Limits::default());
        let (yes, fs) = (F::constant(true), clock());
        let check = |scenario: &str, backend| {
            g.assuming(&fs)
                .with_backend(backend, mocks.options(scenario))
                .check(&yes)
        };
        let r = check("feasible", Backend::Both);
        assert!(r.is_verified());
        assert!(g.fair(&r.lasso.unwrap().fair_run.unwrap(), &fs));
        // No fair run by Lasso, although Rust knows one. Vacuous truth is not agreement.
        let r = check("infeasible", Backend::Lasso);
        assert_eq!(r.verdict, Verdict::Inconclusive(Reason::NoFairBehavior));
        let r = check("infeasible", Backend::Both);
        assert_eq!(r.consensus, Some(Consensus::Disagree));
        assert!(!r.is_verified());
        assert_ne!(r.verdict, Verdict::Inconclusive(Reason::NoFairBehavior));
        // A claimed fair run that is not fair.
        let f = inconclusive(&check("unfair-run", Backend::Lasso));
        assert!(matches!(f, LassoFailure::InvalidTrace(_)), "{f}");
    }

    fn interruption(mocks: &Mocks) {
        let yes = F::constant(true);
        let quick = |scenario: &str| mocks.options(scenario).timeout(Duration::from_millis(200));
        for scenario in ["hang", "silent", "deaf"] {
            let g = explore(Limits::default());
            let start = Instant::now();
            let r = g
                .assuming(&[])
                .with_backend(Backend::Lasso, quick(scenario))
                .check(&yes);
            assert_eq!(
                r.verdict,
                Verdict::Inconclusive(Reason::Timeout),
                "{scenario}"
            );
            assert!(start.elapsed() < Duration::from_secs(5));
        }
        // The deadline of the graph counts too.
        let limits = Limits {
            deadline: Some(Instant::now() + Duration::from_millis(300)),
            ..Limits::default()
        };
        let g = explore(limits);
        let r = g
            .assuming(&[])
            .with_backend(Backend::Lasso, mocks.options("hang"))
            .check(&yes);
        assert_eq!(r.verdict, Verdict::Inconclusive(Reason::Timeout));
        // Cancel from another thread while the worker is busy.
        let cancel = Arc::new(AtomicBool::new(false));
        let limits = Limits {
            cancel: Some(cancel.clone()),
            ..Limits::default()
        };
        let g = explore(limits);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                std::thread::sleep(Duration::from_millis(200));
                cancel.store(true, std::sync::atomic::Ordering::Relaxed);
            });
            let r = g
                .assuming(&[])
                .with_backend(Backend::Lasso, mocks.options("hang"))
                .check(&yes);
            assert_eq!(r.verdict, Verdict::Inconclusive(Reason::Cancelled));
        });
    }

    fn recovery(mocks: &Mocks) {
        let g = explore(Limits::default());
        let yes = F::constant(true);
        // The worker dies on its second question. The next one gets a new worker.
        let mut s = g
            .assuming(&[])
            .with_backend(Backend::Lasso, mocks.options("once"));
        assert!(s.check(&yes).is_verified());
        assert!(matches!(
            inconclusive(&s.check(&yes)),
            LassoFailure::Exited(_)
        ));
        let r = s.check(&yes);
        assert!(r.is_verified() && !r.lasso.unwrap().times.startup.is_zero());
        // It dies while nobody asks. That costs no query.
        let mut s = g
            .assuming(&[])
            .with_backend(Backend::Lasso, mocks.options("one-shot"));
        for _ in 0..3 {
            assert!(s.check(&yes).is_verified());
            std::thread::sleep(Duration::from_millis(200));
        }
        assert!(s.warm_up().is_ok());
        // An answer nobody asked for is not taken for the answer to the next question.
        for scenario in ["twice", "chatter"] {
            let mut s = g
                .assuming(&[])
                .with_backend(Backend::Lasso, mocks.options(scenario));
            assert!(s.check(&yes).is_verified());
            let f = inconclusive(&s.check(&goal()));
            assert!(matches!(f, LassoFailure::Protocol(_)), "{f}");
        }
    }

    fn records(mocks: &Mocks) {
        let g = explore(Limits::default());
        let dir = mocks.0.join("records");
        let fs = clock();
        let check = |scenario: &str, p: &F| {
            g.assuming(&fs)
                .with_backend(Backend::Both, mocks.options(scenario).bundles(&dir))
                .check(p)
        };
        // Agreement leaves nothing behind.
        assert_eq!(check("feasible", &F::constant(true)).bundle, None);
        assert!(!dir.exists());
        for (scenario, p) in [("feasible", goal()), ("satisfying", goal())] {
            let r = check(scenario, &p);
            let path = r.bundle.expect("a record");
            let text = std::fs::read(path.join("bundle.json")).unwrap();
            let j: serde_json::Value = serde_json::from_slice(&text).unwrap();
            assert_eq!(j["schema"], "stateright.lasso-bundle/1");
            assert_eq!(j["query"]["atoms"][0]["name"], "goal");
            assert_eq!(j["graph"]["rows"][0][0], serde_json::json!([1, true]));
            assert!(std::fs::metadata(path.join("request.bin")).unwrap().len() > 100);
        }
        // Without the option nothing is written, and a record that cannot be written is reported.
        let blocked = mocks.0.join("file");
        std::fs::write(&blocked, "").unwrap();
        let r = g
            .assuming(&[])
            .with_backend(Backend::Both, mocks.options("verifies").bundles(&blocked))
            .check(&goal());
        assert!(r.bundle.is_none() && r.bundle_error.is_some());
        assert_eq!(r.consensus, Some(Consensus::Disagree));
    }
}
