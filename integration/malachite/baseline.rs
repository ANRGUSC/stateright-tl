//! The same model under Stateright's own checker, for comparison. Run through `baselines.py`.
//!
//!     baseline run name=ID search=bfs|dfs [key=value ...]
//!
//! Feature `base` is Stateright 0.31.0. Feature `prs` is 0.31.0 with the open pull requests
//! merged (`prs.py`), which adds cycle-aware `eventually`, fairness, leads-to and
//! `always_reachable`.
//!
//! Each Stateright-TL check is attempted in up to three ways. Every row says which.
//!
//! * `direct`: the property as the checker's API states it. Its `eventually` ranges over
//!   maximal paths. A run ends only where no action is enabled, so the adversary must act
//!   while it can. Stateright-TL's runs may leave the adversary idle forever.
//! * `history`: `G timely => F p` as `eventually(an early timer fired || p)`. This reads the
//!   early-timer counter, which the model state carries only under an early-timer budget.
//! * `encoded`: Stateright-TL's question under weak fairness of honest steps, restated by hand
//!   as the invariant "goal reached, or some honest step is enabled". The two agree only
//!   because this graph is acyclic and the goals are stable. The checker does not check that
//!   argument.
//!
//! The pull requests' fairness classes are predicates on an action alone and constrain cycles.
//! This graph has no cycle, and whether a delivery is the adversary's depends on the state, so
//! no fairness class is declared.
use malachite_tl::model::*;
use stateright::{Checker, Model, Path, Property};
use std::collections::HashSet;
use std::time::Instant;

type Condition = fn(&Base, &State) -> bool;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Always,
    Sometimes,
    Eventually,
    #[cfg_attr(not(feature = "prs"), allow(dead_code))]
    Reachable,
}

struct Check {
    /// The Stateright-TL check this row answers.
    property: String,
    how: &'static str,
    /// `None` when the checker's API cannot state it. `note` says why.
    stated: Option<(Kind, Condition)>,
    /// Unique among the model's properties.
    name: &'static str,
    note: &'static str,
}

struct Base {
    m: Tendermint,
    checks: Vec<Check>,
}

/// Goal 0 is "some validator decided", 1 is "all decided", 2 + r is "some decided by round r".
fn goal<const G: u8>(s: &State) -> bool {
    match G {
        0 => props::some_decided(s),
        1 => props::all_decided(s),
        _ => s
            .nodes
            .iter()
            .any(|n| n.decided().is_some() && n.snap.round <= G - 2),
    }
}
fn direct<const G: u8>(_: &Base, s: &State) -> bool {
    goal::<G>(s)
}
fn history<const G: u8>(_: &Base, s: &State) -> bool {
    s.early > 0 || goal::<G>(s)
}
fn encoded<const G: u8>(b: &Base, s: &State) -> bool {
    goal::<G>(s) || b.honest_step(s)
}
fn encoded_timely<const G: u8>(b: &Base, s: &State) -> bool {
    s.early > 0 || goal::<G>(s) || b.honest_step(s)
}
macro_rules! goals {
    ($f:ident) => {
        [
            $f::<0>, $f::<1>, $f::<2>, $f::<3>, $f::<4>, $f::<5>, $f::<6>, $f::<7>, $f::<8>,
            $f::<9>,
        ]
    };
}
const DIRECT: [Condition; 10] = goals!(direct);
const HISTORY: [Condition; 10] = goals!(history);
const ENCODED: [Condition; 10] = goals!(encoded);
const ENCODED_TIMELY: [Condition; 10] = goals!(encoded_timely);

impl Base {
    fn new(cfg: Config) -> Self {
        let counted = cfg.early_budget.is_some();
        let rounds = cfg.max_round;
        assert!(rounds <= 7, "ten goals are defined");
        let mut checks = vec![];
        let mut add = |property: &str, how, stated: Option<(Kind, Condition)>, note| {
            let name = Box::leak(format!("{how}: {property}").into_boxed_str());
            checks.push(Check {
                property: property.to_owned(),
                how,
                stated,
                name,
                note,
            });
        };
        let always = |c: Condition| Some((Kind::Always, c));
        add(
            "agreement",
            "direct",
            always(|_, s| props::agreement(s)),
            "",
        );
        add(
            "valid decisions",
            "direct",
            always(|b, s| props::valid_decisions(&b.m, s)),
            "",
        );
        add(
            "no driver fault",
            "direct",
            always(|_, s| props::no_fault(s)),
            "",
        );
        add(
            "no honest equivocation",
            "direct",
            always(|b, s| props::no_honest_equivocation(&b.m, s)),
            "",
        );
        add(
            "monotone lock valid round decision",
            "direct",
            None,
            "a property of two consecutive states",
        );
        add(
            "a decision is reachable",
            "direct",
            Some((Kind::Sometimes, DIRECT[0])),
            "",
        );
        let named = |g: usize| match g {
            0 => "some decided".to_owned(),
            1 => "all decided".to_owned(),
            _ => format!("some decided by round {}", g - 2),
        };
        for g in 0..2 {
            let p = format!("F {}", named(g));
            add(&p, "direct", Some((Kind::Eventually, DIRECT[g])), "");
            add(&p, "encoded", always(ENCODED[g]), "");
        }
        for g in 0..3 + usize::from(rounds) {
            let p = format!("G timely => F {}", named(g));
            if counted {
                add(&p, "history", Some((Kind::Eventually, HISTORY[g])), "");
                add(&p, "encoded", always(ENCODED_TIMELY[g]), "");
            } else {
                let why = "a condition on actions and the state records no early timer";
                add(&p, "direct", None, why);
            }
        }
        #[cfg(feature = "prs")]
        add(
            "AG EF some decided",
            "direct",
            Some((Kind::Reachable, DIRECT[0])),
            "",
        );
        Base {
            m: Tendermint::new(cfg),
            checks,
        }
    }

    fn honest_step(&self, s: &State) -> bool {
        let mut enabled = vec![];
        self.m.actions(s, &mut enabled);
        enabled.iter().any(|a| !self.m.adversarial(s, a))
    }

    /// Re-execute a reported path on the model and test what it claims.
    fn confirms(&self, kind: Kind, condition: Condition, path: Path<State, Action>) -> bool {
        let steps = path.into_vec();
        let mut s = self.m.init_states().pop().unwrap();
        let mut held = false;
        for (i, (expected, action)) in steps.iter().enumerate() {
            if s != *expected {
                return false;
            }
            held |= condition(self, &s);
            let Some(a) = action else {
                assert_eq!(i + 1, steps.len());
                break;
            };
            let mut enabled = vec![];
            self.m.actions(&s, &mut enabled);
            if !enabled.contains(a) {
                return false;
            }
            s = self.m.next_state(&s, *a).unwrap();
        }
        let mut enabled = vec![];
        self.m.actions(&s, &mut enabled);
        match kind {
            Kind::Always => !condition(self, &s),
            Kind::Sometimes => condition(self, &s),
            Kind::Eventually => !held && enabled.is_empty(),
            Kind::Reachable => {
                // No state satisfying the condition may be reachable from the last one.
                let mut seen = HashSet::from([s.clone()]);
                let mut stack = vec![s];
                while let Some(s) = stack.pop() {
                    if condition(self, &s) || seen.len() > 2_000_000 {
                        return false;
                    }
                    for t in self.next_states(&s) {
                        if seen.insert(t.clone()) {
                            stack.push(t);
                        }
                    }
                }
                true
            }
        }
    }
}

impl Model for Base {
    type State = State;
    type Action = Action;

    fn init_states(&self) -> Vec<State> {
        self.m.init_states()
    }
    fn actions(&self, s: &State, out: &mut Vec<Action>) {
        self.m.actions(s, out)
    }
    fn next_state(&self, s: &State, a: Action) -> Option<State> {
        self.m.next_state(s, a)
    }
    fn format_action(&self, a: &Action) -> String {
        self.m.format_action(a)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        let build = |c: &Check| {
            let (kind, condition) = c.stated?;
            Some(match kind {
                Kind::Always => Property::always(c.name, condition),
                Kind::Sometimes => Property::sometimes(c.name, condition),
                Kind::Eventually => Property::eventually(c.name, condition),
                #[cfg(feature = "prs")]
                Kind::Reachable => Property::always_reachable(c.name, condition),
                #[cfg(not(feature = "prs"))]
                Kind::Reachable => unreachable!(),
            })
        };
        self.checks.iter().filter_map(build).collect()
    }
}

fn report<C: Checker<Base>>(c: C, name: &str, shown: &str, search: &str, limit: usize, t: f64) {
    let build = if cfg!(feature = "prs") { "prs" } else { "base" };
    let b = c.model();
    let complete = c.unique_state_count() < limit;
    let mut found = c.discoveries();
    for check in &b.checks {
        let (verdict, steps, note) = match check.stated {
            None => ("not expressible", 0, check.note),
            Some((kind, condition)) => match found.remove(check.name) {
                Some(path) => {
                    let steps = path.clone().into_actions().len();
                    let verdict = if kind == Kind::Sometimes {
                        "Witness"
                    } else {
                        "Violated"
                    };
                    let ok = b.confirms(kind, condition, path);
                    (
                        verdict,
                        steps,
                        if ok { "replayed" } else { "REPLAY FAILED" },
                    )
                }
                None if !complete => ("Inconclusive", 0, "state limit"),
                None if kind == Kind::Sometimes => ("Unreachable", 0, ""),
                None => ("Verified", 0, ""),
            },
        };
        println!(
            "CSV,{name},{shown},{build},{search},{},{},{},{t:.3},{},{},{verdict},{steps},{note}",
            c.unique_state_count(),
            c.state_count(),
            c.max_depth(),
            check.property,
            check.how,
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (command, rest) = args.split_first().expect("command");
    assert_eq!(command, "run", "unknown command");
    let arg = |key: &str| {
        rest.iter()
            .find_map(|a| a.strip_prefix(key)?.strip_prefix('='))
    };
    let name = arg("name").expect("name");
    let search = arg("search").expect("search");
    let limit: usize = arg("limit").map_or(8_000_000, |v| v.parse().expect("limit"));
    let shown: Vec<&str> = rest
        .iter()
        .map(String::as_str)
        .filter(|a| !a.starts_with("name=") && !a.starts_with("search="))
        .collect();
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let start = Instant::now();
    let builder = Base::new(config(rest))
        .checker()
        .threads(threads)
        .target_state_count(limit);
    let time = || start.elapsed().as_secs_f64();
    match search {
        "bfs" => {
            let c = builder.spawn_bfs().join();
            report(c, name, &shown.join(" "), search, limit, time())
        }
        "dfs" => {
            let c = builder.spawn_dfs().join();
            report(c, name, &shown.join(" "), search, limit, time())
        }
        _ => panic!("unknown search {search}"),
    }
}
