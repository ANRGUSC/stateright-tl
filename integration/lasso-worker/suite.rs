//! Compare the engines on any explored graph. Included by the examples and by the Malachite driver.
//!
//! Prints one JSON object per line: the graph first, then each query of each trial, then the memory used.
use serde_json::json;
use stateright::{Model, temporal::*};
use std::time::Duration;

/// Formulas to check under one set of assumptions.
pub struct Group<S, A> {
    pub fairness: String,
    pub assumptions: Vec<Fairness<S, A>>,
    pub cases: Vec<(String, Formula<S, A>)>,
}

/// The nine formulas and three assumptions of the first Lasso experiment, for two state predicates and a class
/// of steps. The numbers are those of its results.
pub fn standard<S: 'static, A: 'static>(
    p: impl Fn(&S) -> bool + 'static,
    q: impl Fn(&S) -> bool + 'static,
    taken: impl Fn(&S, &A) -> bool + Clone + 'static,
) -> Vec<Group<S, A>> {
    let p = Formula::state("p", p);
    let q = Formula::state("q", q);
    let formulas = [
        p.clone().eventually(),
        p.clone().always(),
        q.clone().eventually().always(),
        q.clone().always().eventually(),
        q.clone().leads_to(p.clone()),
        q.clone().until(p.clone()),
        q.clone().next(),
        p.clone().implies(p.clone().next()).always(),
        p.and(q).eventually(),
    ];
    let weak = taken.clone();
    let classes = [
        vec![],
        vec![Fairness::weak("step", move |s, a, _| weak(s, a))],
        vec![Fairness::strong("step", move |s, a, _| taken(s, a))],
    ];
    classes
        .into_iter()
        .enumerate()
        .map(|(j, assumptions)| Group {
            fairness: j.to_string(),
            assumptions,
            cases: formulas
                .iter()
                .enumerate()
                .map(|(i, f)| (i.to_string(), f.clone()))
                .collect(),
        })
        .collect()
}

fn setting<T: std::str::FromStr>(name: &str, default: T) -> T {
    std::env::var(name).map_or(default, |v| match v.parse() {
        Ok(v) => v,
        Err(_) => panic!("{name}={v:?}"),
    })
}

/// Check everything with the engines in `LASSO_BACKEND`, `LASSO_TRIALS` times. Each group of each trial uses a
/// session of its own, so its first query is a cold start and the others are warm.
pub fn run<M: Model>(
    name: &str,
    g: &Graph<M>,
    explore: Duration,
    groups: &[Group<M::State, M::Action>],
) where
    M::State: Eq,
    M::Action: Clone + PartialEq,
{
    let backend: Backend = setting("LASSO_BACKEND", Backend::Both);
    println!(
        "{}",
        json!({"model": name, "stats": g.stats(), "explore_ms": explore.as_secs_f64() * 1e3})
    );
    for trial in 0..setting("LASSO_TRIALS", 1) {
        for group in groups {
            let mut session = g
                .assuming(&group.assumptions)
                .with_backend(backend, LassoOptions::default())
                .replaying();
            for (property, formula) in &group.cases {
                let report = session.check(formula);
                println!(
                    "{}",
                    json!({"model": name, "trial": trial, "property": property,
                           "fairness": group.fairness, "report": report})
                );
            }
        }
    }
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let peak = status.lines().find_map(|l| l.strip_prefix("VmHWM:"));
    println!("{}", json!({"model": name, "peak": peak.map(str::trim)}));
}
