//! Differential CTL pilot. See docs/spock.md.
#[cfg(not(feature = "temporal"))]
fn main() {
    eprintln!("Enable --features temporal");
}

#[cfg(feature = "temporal")]
fn main() {
    pilot::run()
}

#[cfg(feature = "temporal")]
mod pilot {
    use serde_json::Value;
    use stateright::{
        Model,
        temporal::{Ctl, Graph, Limits, Mode, Verdict},
    };
    use std::{fs, path::Path, process::Command, time::Instant};
    struct Network(Vec<Vec<usize>>);
    impl Model for Network {
        type State = usize;
        type Action = usize;
        fn init_states(&self) -> Vec<usize> {
            vec![0]
        }
        fn actions(&self, s: &usize, out: &mut Vec<usize>) {
            out.extend(&self.0[*s])
        }
        fn next_state(&self, _: &usize, a: usize) -> Option<usize> {
            Some(a)
        }
    }

    fn ids(xs: impl Iterator<Item = usize>) -> String {
        xs.map(|i| i.to_string()).collect::<Vec<_>>().join(",")
    }

    // Closed graph only. Labels depend solely on the original state ID.
    fn export<M: Model>(
        g: &Graph<M>,
        goal: impl Fn(&M::State) -> bool,
        op: &str,
        lift: bool,
    ) -> String {
        let roots = ids(g.initial().iter().copied());
        let mut rows = vec![];
        let mut labels = vec![];
        for (i, s) in g.states().iter().enumerate() {
            let mut targets = g.edges(i).iter().map(|e| e.to).collect::<Vec<_>>();
            if targets.is_empty() {
                targets.push(i)
            }
            targets.sort_unstable();
            targets.dedup();
            rows.push(format!("{i} -> {{{}}}", ids(targets.into_iter())));
            if goal(s) {
                labels.push(format!("self.id == {i}"))
            }
        }
        let table = rows.join(", ");
        let pred = if labels.is_empty() {
            "false".into()
        } else {
            labels.join(" || ")
        };
        let bit = if lift {
            "if x == self.id { !self.bit } else { false }"
        } else {
            "false"
        };
        format!(
            r#"struct State {{ id: Int, bit: Bool }}
impl State {{
 action init() -> State {{ any x in {{{roots}}} {{ State {{ id: x, bit: false }} }} }}
 action next(self) -> State {{
   let edges = {{{table}}};
   any x in edges[self.id] {{ State {{ id: x, bit: {bit} }} }}
 }}
 fn goal(self) -> Bool {{ {pred} }}
 fn query() -> Temporal {{ {op} }}
}}
model pilot {{ init = State::init; next = State::next; properties = [State::query]; deadlock = false; }}
"#
        )
    }

    fn check(file: &Path) -> (bool, u64) {
        let output = Command::new("spock")
            .args(["check", "--json", "--no-cache"])
            .arg(file)
            .output()
            .unwrap();
        let v: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        assert_eq!(v["unchecked"], serde_json::json!([]));
        assert_eq!(v["model"], "pilot");
        let ok = match (output.status.code(), v["outcome"]["kind"].as_str()) {
            (Some(0), Some("ok")) => true,
            (Some(1), Some("property")) if v["outcome"]["name"] == "State::query" => false,
            _ => panic!("{v} {output:?}"),
        };
        (ok, v["distinct"].as_u64().unwrap())
    }

    pub fn run() {
        let dir = std::env::temp_dir().join(format!("srtl-spock-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        eprintln!("Specs in {}", dir.display());
        println!("case,query,native,spock,states,distinct,native_ns,spock_us");
        let mut chain = (1..=64).map(|i| vec![i]).collect::<Vec<_>>();
        chain.push(vec![]);
        for (name, edges, target, expected) in [
            ("retry", vec![vec![0, 1], vec![]], 1, [true, true, false]),
            (
                "lost",
                vec![vec![1, 2], vec![], vec![]],
                1,
                [true, false, false],
            ),
            (
                "fetch",
                vec![vec![1, 2], vec![], vec![1]],
                1,
                [true, true, true],
            ),
            (
                "cycle",
                vec![vec![1, 2], vec![], vec![0]],
                1,
                [true, true, false],
            ),
            ("absent", vec![vec![]], 1, [false, false, false]),
            ("chain", chain, 64, [true, true, true]),
        ] {
            let model = Network(edges);
            let g = Graph::explore(&model, Mode::Terminal, Limits::default()).unwrap();
            let p = Ctl::state("delivered", move |&s| s == target);
            for (i, (q, op, f)) in [
                ("EF", "possibly(State::goal)", p.clone().ef()),
                ("AGEF", "always(possibly(State::goal))", p.clone().ef().ag()),
                ("AF", "inevitably(State::goal)", p.af()),
            ]
            .into_iter()
            .enumerate()
            {
                let start = Instant::now();
                let native = match g.check_ctl(&f) {
                    Verdict::Verified => true,
                    Verdict::Violated(_) => false,
                    x => panic!("{x:?}"),
                };
                let ns = start.elapsed().as_nanos();
                assert_eq!(native, expected[i]);
                for lift in [true, false] {
                    if !lift && !(name == "retry" && q == "AF") {
                        continue;
                    }
                    let file = dir.join(format!("{name}-{q}-{lift}.spock"));
                    let start = Instant::now();
                    fs::write(&file, export(&g, |s| *s == target, op, lift)).unwrap();
                    let (ok, n) = check(&file);
                    println!(
                        "{name},{q}{},{native},{ok},{},{n},{ns},{}",
                        if lift { "" } else { "-raw" },
                        g.states().len(),
                        start.elapsed().as_micros()
                    );
                    assert_eq!(ok, if lift { native } else { true });
                }
            }
        }
    }
}
