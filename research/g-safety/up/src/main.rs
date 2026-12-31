use stateright::*;
use std::time::Instant;
include!("../../table.rs");

impl Model for Table {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> { vec![0] }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        out.extend(0..self.rows[*s].len());
    }
    fn next_state(&self, s: &usize, a: &usize) -> Option<usize> {
        self.rows[*s].get(*a).copied()
    }
}


fn main() {
    let m = input();
    let safe = |i: &usize| m.labels[*i];
    let properties = [Property::always("safe", &safe)];
    let spec = Specification::new(&properties);
    for rep in 0..4 {
        let start = Instant::now();
        let report = m.check(&spec);
        let ns = start.elapsed().as_nanos();
        let found = report.discovery("safe");
        assert_eq!(found.is_none(), m.labels.iter().all(|&x| x));
        if let Some(path) = found {
            let ids = path.states().copied().collect::<Vec<_>>();
            assert_eq!(ids.first(), Some(&0));
            assert!(ids.windows(2).all(|w| m.rows[w[0]].contains(&w[1])));
            assert!(!m.labels[*ids.last().unwrap()]);
        } else {
            assert_eq!(report.unique_state_count(), m.rows.len());
        }
        println!("{rep} {ns} {}", report.unique_state_count());
    }
}
