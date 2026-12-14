//! JSON-lines adapter for differential tests. See validation/compare.py.
use serde::Deserialize;
use stateright::{Model, temporal::*};
use std::io::{self, BufRead};
#[derive(Deserialize)]
struct Case {
    #[serde(default)]
    terminal: bool,
    #[serde(default)]
    impossible: bool,
    init: Vec<usize>,
    edges: Vec<(usize, usize, usize)>,
    p: Vec<usize>,
    #[serde(default)]
    q: Vec<usize>,
    #[serde(default)]
    op: String,
    #[serde(default)]
    label: usize,
    #[serde(default)]
    fair: Vec<(bool, usize)>,
}
impl Model for Case {
    type State = usize;
    type Action = (usize, usize);
    fn init_states(&self) -> Vec<usize> {
        self.init.clone()
    }
    fn actions(&self, s: &usize, a: &mut Vec<Self::Action>) {
        a.extend(self.edges.iter().filter(|e| e.0 == *s).map(|e| (e.1, e.2)))
    }
    fn next_state(&self, _: &usize, a: Self::Action) -> Option<usize> {
        Some(a.1)
    }
}
fn main() {
    for line in io::stdin().lock().lines() {
        let m: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let g = Graph::explore(
            &m,
            if m.terminal {
                Mode::Terminal
            } else {
                Mode::Tlc
            },
            Limits::default(),
        )
        .unwrap();
        let mut fs: Vec<_> = m
            .fair
            .iter()
            .map(|&(strong, label)| {
                let test = move |_: &usize, a: &(usize, usize), _: &usize| a.0 == label;
                if strong {
                    Fairness::strong("sf", test)
                } else {
                    Fairness::weak("wf", test)
                }
            })
            .collect();

        if m.impossible {
            fs.push(Fairness::weak("impossible", |_, _, _| false).enabled(|_| true))
        }
        let pp = m.p.clone();
        let qq = m.q.clone();
        let label = m.label;
        let p = Formula::state("P", move |s| pp.contains(s));
        let q = Formula::state("Q", move |s| qq.contains(s));
        let a = Formula::step("A", move |_, a: Option<&(usize, usize)>, _| {
            a.is_some_and(|a| a.0 == label)
        });
        let f = match m.op.as_str() {
            "" | "F" => p.eventually(),
            "G" => p.always(),
            "GF" => p.eventually().always(),
            "FG" => p.always().eventually(),
            "lead" => p.leads_to(q),
            "U" => p.until(q),
            "R" => p.release(q),
            "W" => p.weak_until(q),
            "action" => a.eventually().always(),
            "nested" => p.eventually().always().implies(q.always().eventually()),
            "choice" => p.eventually().or(q.eventually()).always(),
            "response" => p.leads_to(q.always()),
            _ => panic!("unsupported formula"),
        };
        let v = g.check(&f, &fs);
        if let Ok(w) = std::env::var("COMPARE_PARALLEL") {
            let result = g.check_parallel(&f, &fs, w.parse().unwrap());
            assert_eq!(
                std::mem::discriminant(&v),
                std::mem::discriminant(&result),
                "{result:?}"
            );
            if let Verdict::Violated(t) = &result {
                assert!(g.replay(t) && g.fair(t, &fs) && g.holds(t, &f) == Some(false));
            }
        }
        #[cfg(feature = "temporal-disk")]
        if std::env::var_os("COMPARE_DISK").is_some() {
            let d = DiskGraph::explore(&m, g.mode(), Limits::default(), ":memory:", "test", 128)
                .unwrap();
            let result = d.check(&f, &fs);
            assert_eq!(
                std::mem::discriminant(&v),
                std::mem::discriminant(&result),
                "{result:?}"
            );
            if let Verdict::Violated(t) = &result {
                assert!(g.replay(t) && g.fair(t, &fs) && g.holds(t, &f) == Some(false));
            }
        }
        if matches!(m.op.as_str(), "" | "F") {
            let other = g.fair_eventually(|s| m.p.contains(s), &fs);
            assert_eq!(std::mem::discriminant(&v), std::mem::discriminant(&other));
        }
        if let Verdict::Violated(t) = &v {
            assert!(g.replay(t) && g.fair(t, &fs));
            if std::env::var_os("EMIT_WORD").is_some() {
                let word = t
                    .prefix
                    .iter()
                    .chain(&t.cycle)
                    .map(|&(i, k)| {
                        let e = &g.edges(i)[k];
                        (g.states()[i], e.action.map(|a| a.0))
                    })
                    .collect::<Vec<_>>();
                println!(
                    "{}",
                    serde_json::json!({"entry":t.prefix.len(),"word":word})
                );
                continue;
            }
        }
        println!("{}", serde_json::to_string(&v).unwrap());
    }
}
