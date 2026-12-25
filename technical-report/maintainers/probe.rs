//! Run via compare.sh. The transition relation and Property are identical across builds.
//! compare.sh sets `spec` for checkouts with `Specification`, where properties
//! are no longer part of the model.
#[cfg(not(any(exact, spec)))]
use stateright::Checker;
use stateright::{Model, Property};

#[derive(Clone, Copy)]
struct Case {
    graph: u16,
    roots: u8,
    goal: u8,
}

impl Model for Case {
    type State = u8;
    type Action = u8;
    fn init_states(&self) -> Vec<u8> {
        (0..3).filter(|s| self.roots & (1 << s) != 0).collect()
    }
    fn actions(&self, s: &u8, out: &mut Vec<u8>) {
        out.extend((0..3).filter(|t| self.graph & (1 << (3 * s + t)) != 0));
    }
    fn next_state(&self, _: &u8, a: u8) -> Option<u8> {
        Some(a)
    }
    #[cfg(not(spec))]
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::eventually("hit", |m: &Case, s: &u8| {
            m.goal & (1u8 << s) != 0
        })]
    }
}

impl Case {
    // Independent least fixed point. A terminal outside the goal stays bad.
    fn must_hit(self) -> bool {
        let mut good = self.goal;
        loop {
            let before = good;
            for s in 0..3 {
                let row = ((self.graph >> (3 * s)) & 7) as u8;
                if row != 0 && row & !before == 0 {
                    good |= 1 << s;
                }
            }
            if before == good {
                return self.roots & !good == 0;
            }
        }
    }

    #[cfg(all(spec, not(exact)))]
    fn found(self, engine: &str) -> bool {
        use stateright::{BfsChecker, DfsChecker, Specification};
        let hit = |s: &u8| self.goal & (1u8 << s) != 0;
        let properties = [Property::eventually("hit", &hit)];
        let spec = Specification::new(&properties);
        let report = match engine {
            "bfs" => BfsChecker::default().check(&self, &spec),
            "dfs" => DfsChecker::default().check(&self, &spec),
            _ => panic!("unknown engine"),
        };
        let found = report.discovery("hit").is_some();
        let verdict = report.verdict("hit");
        assert_eq!(found, verdict == stateright::Verdict::Violated);
        assert_eq!(!found, verdict == stateright::Verdict::Satisfied);
        found
    }

    #[cfg(not(any(exact, spec)))]
    fn found(self, engine: &str) -> bool {
        let b = self.checker().threads(1);
        match engine {
            "bfs" => b.spawn_bfs().join().discovery("hit").is_some(),
            "dfs" => b.spawn_dfs().join().discovery("hit").is_some(),
            _ => panic!("unknown engine"),
        }
    }

    #[cfg(exact)]
    fn found(self, engine: &str) -> bool {
        use stateright::temporal::{Graph, Limits, Mode, Verdict};
        assert_eq!(engine, "graph");
        let g = Graph::explore(&self, Mode::Terminal, Limits::default()).unwrap();
        #[cfg(spec)]
        let hit = |s: &u8| self.goal & (1u8 << s) != 0;
        #[cfg(spec)]
        let results = g.properties(&stateright::Specification::new(&[Property::eventually(
            "hit", &hit,
        )]));
        #[cfg(not(spec))]
        let results = g.properties();
        match &results[0].1 {
            Verdict::Verified => false,
            Verdict::Violated(t) => {
                assert!(!t.cycle.is_empty() && g.replay(t));
                assert!(t
                    .prefix
                    .iter()
                    .chain(&t.cycle)
                    .all(|&(i, _)| self.goal & (1 << g.states()[i]) == 0));
                true
            }
            other => panic!("unexpected result {other:?}"),
        }
    }
}

fn main() {
    let engine = std::env::args().nth(1).unwrap();
    let (mut holds, mut bad, mut found, mut alarms) = (0, 0, 0, 0);
    for graph in 0..512 {
        for roots in 1..8 {
            for goal in 0..8 {
                let c = Case { graph, roots, goal };
                match (c.must_hit(), c.found(&engine)) {
                    (true, hit) => {
                        holds += 1;
                        alarms += hit as usize;
                    }
                    (false, hit) => {
                        bad += 1;
                        found += hit as usize;
                    }
                }
            }
        }
    }
    assert_eq!(holds + bad, 28672);
    println!("{engine},{holds},{bad},{found},{},{alarms}", bad - found);
}
