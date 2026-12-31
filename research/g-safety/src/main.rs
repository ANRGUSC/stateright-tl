use stateright::{Model, temporal::{Ctl, Formula, Graph, Mode, Verdict}};
use std::time::Instant;
include!("../table.rs");

impl Model for Table {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> { vec![0] }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        out.extend(0..self.rows[*s].len());
    }
    fn next_state(&self, s: &usize, a: usize) -> Option<usize> {
        self.rows[*s].get(a).copied()
    }
}


fn check_rows(g: &Graph<'_, Table>, m: &Table) {
    let n = m.rows.len();
    assert_eq!(g.states().len(), n);
    assert_eq!(g.initial(), &[0]);
    for (s, row) in m.rows.iter().enumerate() {
        assert_eq!(g.states()[s], s);
        let edges = g.edges(s);
        assert_eq!(edges.len(), row.len().max(1));
        if row.is_empty() {
            assert_eq!(edges[0].to, s);
            assert_eq!(edges[0].action, None);
        }
        for (j, &t) in row.iter().enumerate() {
            assert_eq!((edges[j].action,edges[j].to),(Some(j),t));
        }
    }
}

// Rebuild once per trial, and time the two queries on the same stored graph.
fn main() {
    let m = &input();
    let fast = std::env::args().nth(1).unwrap() == "fast";
    let labels = m.labels.clone();
    let ctl = Ctl::state("safe", move |s: &usize| labels[*s]).ag();
    let labels = m.labels.clone();
    let ltl = Formula::state("safe", move |s: &usize| labels[*s]).always();
    let mut first = None;
    for rep in 0..4 {
        let start = Instant::now();
        let g = Graph::explore(m, Mode::Terminal, Default::default()).unwrap();
        let build_ns = start.elapsed().as_nanos();
        check_rows(&g, m);
        let start = Instant::now();
        let labels = g.ctl_labels(&ctl).unwrap();
        let ctl_ns = start.elapsed().as_nanos();
        let start = Instant::now();
        let result = if fast { g.check_research(&ltl, &[]) } else { g.check(&ltl, &[]) };
        let ltl_ns = start.elapsed().as_nanos();
        match result {
            Verdict::Verified => assert!(labels[0]),
            Verdict::Violated(t) => {
                assert!(!labels[0] && g.replay(&t));
                assert_eq!(g.holds(&t, &ltl), Some(false));
            }
            x => panic!("inconclusive safety query {x:?}"),
        }
        assert_eq!(labels.len(), m.rows.len());
        if let Some(previous) = &first {
            assert_eq!(previous, &labels);
        } else {
            println!("labels {}", labels.iter().map(|x| if *x {'1'} else {'0'}).collect::<String>());
            first = Some(labels);
        }
        println!("{rep} {build_ns} {ctl_ns} {ltl_ns}");
    }
}


#[test]
fn differential() {
    use stateright::temporal::Fairness;
    // All two-vertex directed graphs and labelings, including deadlocks.
    for mask in 0u32..16 {
        let m = Table { labels: vec![], rows: (0..2).map(|i|
            (0..2).filter(|j| mask & (1u32 << (2*i+*j)) != 0).collect()).collect() };
        for mode in [Mode::Tlc, Mode::Terminal] {
            let g = Graph::explore(&m, mode, Default::default()).unwrap();
            for bits in 0u32..4 {
                let f = Formula::state("p", move |s: &usize| bits & (1u32 << *s) != 0).always();
                let fast = g.check_research(&f, &[]);
                match g.check(&f, &[]) {
                    Verdict::Verified => assert_eq!(fast, Verdict::Verified),
                    Verdict::Violated(_) => {
                        let Verdict::Violated(t) = fast else { panic!() };
                        assert!(!t.cycle.is_empty() && g.replay(&t));
                        assert_eq!(g.holds(&t, &f), Some(false));
                    }
                    other => panic!("{other:?}"),
                }
                let fair = [Fairness::weak("change", |s:&usize,_:&usize,t:&usize| s!=t)];
                assert_eq!(g.check_research(&f,&fair), g.check(&f,&fair));
            }
            for f in [Formula::step("step", |s,_,t| s==t).always(),
                      Formula::state("one", |s: &usize| *s==1).eventually()] {
                assert_eq!(g.check_research(&f,&[]), g.check(&f,&[]));
            }
        }
    }
}
