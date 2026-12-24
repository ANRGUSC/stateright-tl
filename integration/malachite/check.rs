//! Experiments on Malachite's consensus driver. Run through `run.py`.
//!
//!     check size   [key=value ...]             reachable graph of one configuration
//!     check run    name=ID out=DIR [key=value ...]   every check, one CSV row per check
//!     check groups [max=N] [key=value ...]     violations of agreement and termination, grouped
//!     check partial [key=value ...]            look for violations in the first `limit` states
//!     check replay FILE                        re-execute an exported trace without the checker
//!     check audit  [key=value ...]             compare every pair of merged states
//!     check compare name=ID [termination=1] [key=value ...]   queries by Rust and Lasso, see ../lasso-worker
//!
//! Configuration keys: faulty (bit mask, bit i is validator i), rounds (highest round), values,
//! invalid, app, relay (polka certificates), rcert (round certificates), certs, nil, precommits, anyround, sched (unordered, batch or turn), adversary and
//! early (budgets, `inf` for none), timely (first timely round), quorum (a/b), limit (states).
#![allow(clippy::type_complexity)]
use malachite_tl::model::*;
use serde::{Deserialize, Serialize};
use stateright::temporal::*;
use stateright::Model;
use std::sync::Arc;
use std::time::Instant;

#[cfg(feature = "lasso")]
#[path = "../lasso-worker/suite.rs"]
mod suite;

fn arg<'a>(args: &'a [String], key: &str) -> Option<&'a str> {
    args.iter()
        .find_map(|a| a.strip_prefix(key)?.strip_prefix('='))
}

type G<'a> = Graph<'a, Tendermint>;

fn explore<'a>(m: &'a Tendermint, args: &[String]) -> Result<G<'a>, Reason> {
    let cap = arg(args, "limit").map_or(8_000_000, |v| v.parse().expect("limit"));
    let limits = Limits {
        states: Some(cap),
        ..Limits::default()
    };
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    Graph::parallel(m, Mode::Tlc, limits, workers)
}

fn brief(v: &Verdict) -> String {
    match v {
        Verdict::Verified => "Verified".into(),
        Verdict::Violated(_) => "Violated".into(),
        Verdict::Witness(_) => "Witness".into(),
        Verdict::Unreachable => "Unreachable".into(),
        Verdict::Inconclusive(r) => format!("Inconclusive({r:?})"),
    }
}

/// An exported counterexample. `replay` needs nothing else.
#[derive(Serialize, Deserialize)]
struct Export {
    name: String,
    property: String,
    config: Config,
    /// Actions from the initial state.
    prefix: Vec<Action>,
    /// For a liveness violation the run then stays in the state reached, forever.
    stutters: bool,
}

/// Independent answer for "every fair run reaches `goal`", optionally among runs whose every
/// step is timely. The model's graph is acyclic apart from stutter loops and `goal` is stable,
/// so the claim fails exactly when a state outside `goal` with no enabled honest step can be
/// reached through states outside `goal`. This is plain search. It uses none of the checker's
/// tableau, product or fairness code.
fn oracle(g: &G, m: &Tendermint, goal: &dyn Fn(&State) -> bool, timely: bool) -> bool {
    let mut seen = vec![false; g.states().len()];
    let mut stack: Vec<usize> = g.initial().to_vec();
    for &i in &stack {
        seen[i] = true;
    }
    while let Some(i) = stack.pop() {
        let s = &g.states()[i];
        if goal(s) {
            continue;
        }
        let mut honest = false;
        for e in g.edges(i) {
            let Some(a) = &e.action else { continue };
            honest |= !m.adversarial(s, a);
            if timely && m.premature(s, a, 0) {
                continue;
            }
            if !seen[e.to] {
                seen[e.to] = true;
                stack.push(e.to);
            }
        }
        if !honest {
            return false;
        }
    }
    true
}

struct Row<'a> {
    name: &'a str,
    args: String,
    stats: Stats,
    build: f64,
}
impl Row<'_> {
    fn emit(&self, property: &str, verdict: &str, seconds: f64, steps: usize, note: &str) {
        // Completion adds one stutter loop per state in this mode. Report real transitions.
        println!(
            "CSV,{},{},{},{},{},{:.3},{},{},{:.3},{},{}",
            self.name,
            self.args,
            self.stats.states,
            self.stats.edges - self.stats.states,
            self.stats.depth,
            self.build,
            property,
            verdict,
            seconds,
            steps,
            note
        );
    }
}

type Goal = Box<dyn Fn(&State) -> bool>;

fn run(args: &[String]) {
    let name = arg(args, "name").expect("name");
    let out = arg(args, "out").expect("out");
    let cfg = config(args);
    let rounds = cfg.max_round;
    let shown: Vec<&str> = args
        .iter()
        .map(String::as_str)
        .filter(|a| !a.starts_with("name=") && !a.starts_with("out="))
        .collect();
    let m = Arc::new(Tendermint::new(cfg.clone()));
    let start = Instant::now();
    let g = match explore(&m, args) {
        Ok(g) => g,
        Err(r) => {
            println!(
                "CSV,{name},{},,,,{:.3},graph,Inconclusive({r:?}),,,",
                shown.join(" "),
                start.elapsed().as_secs_f64()
            );
            return;
        }
    };
    let row = Row {
        name,
        args: shown.join(" "),
        stats: g.stats(),
        build: start.elapsed().as_secs_f64(),
    };
    let export = |property: &str, t: &Trace| -> usize {
        assert!(
            g.replay(t),
            "{property}: trace does not replay on the model"
        );
        let e = Export {
            name: name.to_owned(),
            property: property.to_owned(),
            config: cfg.clone(),
            prefix: t
                .prefix
                .iter()
                .filter_map(|&(s, k)| g.edges(s)[k].action)
                .collect(),
            stutters: !t.cycle.is_empty(),
        };
        let stem = format!(
            "{out}/{name}.{}",
            property.replace([' ', '/', '>', ','], "_")
        );
        std::fs::create_dir_all(out).unwrap();
        std::fs::write(
            format!("{stem}.json"),
            serde_json::to_string_pretty(&e).unwrap() + "\n",
        )
        .unwrap();
        std::fs::write(format!("{stem}.txt"), g.display(t).unwrap() + "\n").unwrap();
        e.prefix.len()
    };

    // Safety. These inspect every reachable state or every real step.
    let model = m.clone();
    let valid = move |s: &State| props::valid_decisions(&model, s);
    let model = m.clone();
    let consistent = move |s: &State| props::no_honest_equivocation(&model, s);
    let safety: [(&str, Box<dyn Fn() -> Verdict + '_>); 5] = [
        ("agreement", Box::new(|| g.invariant(props::agreement))),
        ("valid decisions", Box::new(|| g.invariant(&valid))),
        ("no driver fault", Box::new(|| g.invariant(props::no_fault))),
        (
            "no honest equivocation",
            Box::new(|| g.invariant(&consistent)),
        ),
        (
            "monotone lock valid round decision",
            Box::new(|| g.step_invariant(|s, _, t| props::monotone(s, t))),
        ),
    ];
    for (property, check) in safety {
        let t0 = Instant::now();
        let v = check();
        let steps = match &v {
            Verdict::Violated(t) => export(property, t),
            _ => 0,
        };
        row.emit(property, &brief(&v), t0.elapsed().as_secs_f64(), steps, "");
    }
    let t0 = Instant::now();
    let v = g.reach(props::some_decided);
    let steps = match &v {
        Verdict::Witness(t) => t.prefix.len(),
        _ => 0,
    };
    row.emit(
        "a decision is reachable",
        &brief(&v),
        t0.elapsed().as_secs_f64(),
        steps,
        "",
    );

    // Liveness. Honest steps are weakly fair. The adversary is never obliged to act.
    let fair = || {
        let m = m.clone();
        [Fairness::weak(
            "honest steps",
            move |s: &State, a: &Action, _: &State| !m.adversarial(s, a),
        )]
    };
    let some = Formula::state("some decided", props::some_decided);
    let all = Formula::state("all decided", props::all_decided);
    let model = m.clone();
    let timely = Formula::step("timely", move |s: &State, a: Option<&Action>, _: &State| {
        a.is_none_or(|a| !model.premature(s, a, 0))
    });
    let by = |r: u8| {
        move |s: &State| {
            s.nodes
                .iter()
                .any(|n| n.decided().is_some() && n.snap.round <= r)
        }
    };
    let synchronous = |p: Formula<State, Action>| timely.clone().always().implies(p.eventually());
    let mut live: Vec<(String, Formula<State, Action>, bool, Goal, bool)> = vec![
        (
            "F some decided without fairness".into(),
            some.clone().eventually(),
            false,
            Box::new(props::some_decided),
            false,
        ),
        (
            "F some decided".into(),
            some.clone().eventually(),
            true,
            Box::new(props::some_decided),
            false,
        ),
        (
            "G timely => F some decided".into(),
            synchronous(some.clone()),
            true,
            Box::new(props::some_decided),
            true,
        ),
        (
            "F all decided".into(),
            all.clone().eventually(),
            true,
            Box::new(props::all_decided),
            false,
        ),
        (
            "G timely => F all decided".into(),
            synchronous(all),
            true,
            Box::new(props::all_decided),
            true,
        ),
    ];
    for r in 0..=rounds {
        live.push((
            format!("G timely => F some decided by round {r}"),
            synchronous(Formula::state(format!("decided by {r}"), by(r))),
            true,
            Box::new(by(r)),
            true,
        ));
    }
    for (property, formula, fairness, goal, timely_only) in &live {
        let t0 = Instant::now();
        let fs = fair();
        let fs: &[Fairness<State, Action>] = if *fairness { &fs } else { &[] };
        let v = g.check(formula, fs);
        let seconds = t0.elapsed().as_secs_f64();
        let mut note = "";
        let steps = match &v {
            Verdict::Violated(t) => {
                assert!(g.fair(t, fs), "{property}: counterexample is not fair");
                assert_eq!(g.holds(t, formula), Some(false), "{property}");
                export(property, t)
            }
            _ => 0,
        };
        if *fairness {
            let expect = oracle(&g, &m, goal.as_ref(), *timely_only);
            let agrees = match &v {
                Verdict::Verified => expect,
                Verdict::Violated(_) => !expect,
                _ => false,
            };
            note = if agrees {
                "oracle agrees"
            } else {
                "ORACLE DISAGREES"
            };
        }
        row.emit(property, &brief(&v), seconds, steps, note);
    }
}

/// The standard formulas, then the termination claims of `run`.
#[cfg(feature = "lasso")]
fn compare(args: &[String]) {
    let name = arg(args, "name").expect("name");
    let (own, model): (Vec<_>, Vec<_>) = args
        .iter()
        .cloned()
        .partition(|a| a.starts_with("termination="));
    let m = Arc::new(Tendermint::new(config(&model)));
    let start = Instant::now();
    let g = explore(&m, args).unwrap();
    let time = start.elapsed();
    let honest = |m: &Arc<Tendermint>| {
        let m = m.clone();
        move |s: &State, a: &Action| !m.adversarial(s, a)
    };
    let mut groups = suite::standard(props::some_decided, props::all_decided, honest(&m));
    if arg(&own, "termination") == Some("1") {
        let model = m.clone();
        let timely = Formula::step("timely", move |s: &State, a: Option<&Action>, _: &State| {
            a.is_none_or(|a| !model.premature(s, a, 0))
        });
        let some = Formula::state("some decided", props::some_decided).eventually();
        let all = Formula::state("all decided", props::all_decided).eventually();
        let step = honest(&m);
        groups.push(suite::Group {
            fairness: "honest steps".into(),
            assumptions: vec![Fairness::weak("honest steps", move |s, a, _| step(s, a))],
            cases: vec![
                ("F some decided".into(), some.clone()),
                ("F all decided".into(), all.clone()),
                (
                    "G timely => F some decided".into(),
                    timely.clone().always().implies(some),
                ),
                (
                    "G timely => F all decided".into(),
                    timely.always().implies(all),
                ),
            ],
        });
    }
    suite::run(name, &g, time, &groups);
}

/// The value and round each validator has locked, if any.
type Locks = Vec<Option<(u8, u8)>>;
fn locks(s: &State) -> Locks {
    s.nodes.iter().map(|n| n.snap.locked).collect()
}
fn show<K: std::fmt::Debug>(g: &G, what: &str, found: &Violations<K>, start: Instant) {
    println!(
        "{what}: {} groups, {:?}, {:.3} s",
        found.groups.len(),
        found.coverage,
        start.elapsed().as_secs_f64()
    );
    for x in &found.groups {
        assert!(g.replay(&x.trace));
        let steps = x.trace.prefix.len();
        println!(
            "  {:?}: seen {}, {steps} steps{}",
            x.key,
            x.seen,
            if x.follows { ", after another" } else { "" }
        );
    }
}
/// Violations of agreement by the kind of step that caused them. Missed decisions, with honest
/// steps weakly fair, by what is locked when the run comes to rest.
fn groups(args: &[String]) {
    let m = Arc::new(Tendermint::new(config(args)));
    let g = explore(&m, args).expect("graph");
    println!("{} states", g.stats().states);
    let start = Instant::now();
    println!(
        "agreement, first only: {}, {:.3} s",
        brief(&g.invariant(props::agreement)),
        start.elapsed().as_secs_f64()
    );
    let start = Instant::now();
    let found = g.invariant_violations(props::agreement, |_, a, _| match a {
        Some(Action::Deliver { .. }) => "deliver",
        Some(Action::Drain { .. }) => "drain",
        Some(Action::Timeout { .. }) => "timeout",
        Some(Action::Value { .. }) => "value",
        Some(Action::Pass { .. }) => "pass",
        None => "initially",
    });
    show(&g, "agreement", &found, start);

    let model = m.clone();
    let fs = [Fairness::weak(
        "honest steps",
        move |s: &State, a: &Action, _: &State| !model.adversarial(s, a),
    )];
    let p = Formula::state("some decided", props::some_decided).eventually();
    let start = Instant::now();
    println!(
        "decision, first only: {}, {:.3} s",
        brief(&g.check(&p, &fs)),
        start.elapsed().as_secs_f64()
    );
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    let start = Instant::now();
    let found = g.sample_violations(&p, &fs, workers, |t| locks(&g.states()[t.cycle[0].0]));
    show(&g, "decision, sampled", &found, start);
    let start = Instant::now();
    let rule = Rule::settles(locks);
    let max = arg(args, "max").map_or(100, |v| v.parse().expect("max"));
    let found = g.all_violations(&p, &fs, &rule, max, workers);
    show(&g, "decision, all", &found, start);
    let start = Instant::now();
    let assuming = g.assuming(&fs);
    let found = g.all_violations_with(&p, &fs, &rule, max, |p| assuming.check(p));
    show(&g, "decision, all one by one", &found, start);
}

/// What the first `limit` states show about a configuration that may be too large.
fn partial(args: &[String]) {
    let m = Arc::new(Tendermint::new(config(args)));
    let limits = Limits {
        states: arg(args, "limit").map(|v| v.parse().expect("limit")),
        ..Limits::default()
    };
    let start = Instant::now();
    let g = Partial::explore(&*m, Mode::Tlc, limits).expect("initial state");
    let open = (0..g.states().len()).filter(|&i| g.open(i)).count();
    println!(
        "{} states, {open} of them open, cut off by {:?}, {:.1} s",
        g.states().len(),
        g.missing(),
        start.elapsed().as_secs_f64()
    );
    let model = m.clone();
    let fs = [Fairness::weak(
        "honest steps",
        move |s: &State, a: &Action, _: &State| !model.adversarial(s, a),
    )];
    let p = Formula::state("some decided", props::some_decided).eventually();
    for (what, check) in [
        (
            "agreement",
            &(|| g.invariant(props::agreement)) as &dyn Fn() -> Verdict,
        ),
        ("decision", &|| g.check(&p, &fs)),
    ] {
        let start = Instant::now();
        let v = check();
        let steps = match &v {
            Verdict::Violated(t) => {
                assert!(g.replay(t));
                t.prefix.len()
            }
            _ => 0,
        };
        println!(
            "{what}: {}, {steps} steps, {:.3} s",
            brief(&v),
            start.elapsed().as_secs_f64()
        );
    }
}

/// Re-execute an exported trace on fresh drivers. No graph and no checker are involved.
fn replay(path: &str) {
    let e: Export = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let m = Tendermint::new(e.config.clone());
    let mut s = m.init_states().pop().unwrap();
    println!("  0  {:<58} {s:?}", "start");
    for (i, a) in e.prefix.iter().enumerate() {
        let mut enabled = vec![];
        m.actions(&s, &mut enabled);
        assert!(enabled.contains(a), "step {i}: {a:?} is not enabled");
        s = m.next_state(&s, *a).unwrap();
        println!("{:>3}  {:<58} {s:?}", i + 1, m.format_action(a));
    }
    let mut enabled = vec![];
    m.actions(&s, &mut enabled);
    let honest = enabled.iter().filter(|a| !m.adversarial(&s, a)).count();
    println!(
        "final: decisions {:?}, enabled honest steps {honest}, enabled adversary steps {}",
        s.nodes.iter().map(|n| n.decided()).collect::<Vec<_>>(),
        enabled.len() - honest
    );
    let stuck = e.stutters && honest == 0;
    let confirmed = match e.property.as_str() {
        "agreement" => !props::agreement(&s),
        "valid decisions" => !props::valid_decisions(&m, &s),
        "no driver fault" => !props::no_fault(&s),
        "no honest equivocation" => !props::no_honest_equivocation(&m, &s),
        p if p.contains("without fairness") => e.stutters && !props::some_decided(&s),
        p if p.contains("by round") => {
            let r: u8 = p.rsplit(' ').next().unwrap().parse().unwrap();
            let in_time = |n: &Node| n.decided().is_some() && n.snap.round <= r;
            stuck && !s.nodes.iter().any(in_time)
        }
        p if p.contains("all decided") => stuck && !props::all_decided(&s),
        p if p.contains("some decided") => stuck && !props::some_decided(&s),
        _ => panic!("no end condition is defined for {}", e.property),
    };
    assert!(
        confirmed,
        "the replayed run does not violate {}",
        e.property
    );
    println!(
        "confirmed: this run of the Malachite drivers violates \"{}\"",
        e.property
    );
}

/// State identity is a snapshot, and a state keeps the input history of whichever path reached
/// it first. Visit the whole graph. Whenever another history reaches a state already kept,
/// require the same enabled actions and the same successors. `search=dfs` keeps other
/// representatives than the default breadth-first order.
fn audit(args: &[String]) {
    let m = Tendermint::new(config(args));
    let deep = arg(args, "search") == Some("dfs");
    let mut seen: std::collections::HashSet<State> = m.init_states().into_iter().collect();
    let mut queue: std::collections::VecDeque<State> = seen.iter().cloned().collect();
    let (mut pairs, mut bad) = (0usize, 0usize);
    while let Some(s) = if deep {
        queue.pop_back()
    } else {
        queue.pop_front()
    } {
        for (a, t) in m.next_steps(&s) {
            let Some(kept) = seen.get(&t) else {
                seen.insert(t.clone());
                queue.push_back(t);
                continue;
            };
            if (kept.nodes.iter().zip(&t.nodes)).all(|(x, y)| x.hist == y.hist) {
                continue;
            }
            pairs += 1;
            let (left, right) = (m.next_steps(kept), m.next_steps(&t));
            if left != right {
                bad += 1;
                if bad <= 3 {
                    println!(
                        "MISMATCH after {}
  state {t:?}",
                        m.format_action(&a)
                    );
                    for (x, y) in kept.nodes.iter().zip(&t.nodes) {
                        if x.hist != y.hist {
                            println!(
                                "  v{} kept {:?}
  v{} new  {:?}",
                                x.addr, x.hist, y.addr, y.hist
                            );
                        }
                    }
                    for ((a, x), (b, y)) in left.iter().zip(&right) {
                        if (a, x) == (b, y) {
                            continue;
                        }
                        println!(
                            "  kept: {}
  new:  {}",
                            m.format_action(a),
                            m.format_action(b)
                        );
                        for (u, v) in x.nodes.iter().zip(&y.nodes) {
                            let part = |n: &Node| {
                                format!(
                                    "{:?} got={:?} timers={} want={} {:?}",
                                    n.snap, n.got, n.timers, n.want, n.halt
                                )
                            };
                            if part(u) != part(v) {
                                println!(
                                    "  kept v{} {}
  new  v{} {}",
                                    u.addr,
                                    part(u),
                                    v.addr,
                                    part(v)
                                );
                            }
                        }
                        if (x.sent, &x.queue) != (y.sent, &y.queue) {
                            println!(
                                "  kept sent={:?} queue={:?}
  new  sent={:?} queue={:?}",
                                x.sent, x.queue, y.sent, y.queue
                            );
                        }
                    }
                    if left.len() != right.len() {
                        println!("  kept has {} steps, new has {}", left.len(), right.len());
                    }
                }
            }
        }
    }
    println!(
        "states={} merged pairs compared={pairs} mismatches={bad}",
        seen.len()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (command, rest) = args.split_first().expect("command");
    match command.as_str() {
        "size" => {
            let cfg = config(rest);
            println!("{cfg:?}");
            let m = Tendermint::new(cfg);
            let start = Instant::now();
            match explore(&m, rest) {
                Ok(g) => {
                    let st = g.stats();
                    println!(
                        "states={} transitions={} depth={} seconds={:.1}",
                        st.states,
                        st.edges - st.states,
                        st.depth,
                        start.elapsed().as_secs_f64()
                    );
                    println!("agreement: {}", brief(&g.invariant(props::agreement)));
                    println!("no fault:  {}", brief(&g.invariant(props::no_fault)));
                    println!("decision:  {}", brief(&g.reach(props::some_decided)));
                }
                Err(r) => println!(
                    "incomplete: {r:?} after {:.1}s",
                    start.elapsed().as_secs_f64()
                ),
            }
        }
        "run" => run(rest),
        "groups" => groups(rest),
        "partial" => partial(rest),
        "replay" => replay(&rest[0]),
        "audit" => audit(rest),
        #[cfg(feature = "lasso")]
        "compare" => compare(rest),
        other => panic!("unknown command {other}"),
    }
}
