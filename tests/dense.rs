#![cfg(feature = "temporal")]
use stateright::{temporal::*, Model};
struct Machine(usize);
impl Model for Machine {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        vec![2, 0]
    }
    fn actions(&self, s: &usize, a: &mut Vec<usize>) {
        a.extend((0..3).filter(|i| self.0 & (1 << (s * 3 + i)) != 0))
    }
    fn next_state(&self, _: &usize, a: usize) -> Option<usize> {
        Some(a)
    }
}
#[test]
fn dense_paths() {
    for mask in 0..512 {
        let m = Machine(mask);
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::explore(&m, mode, Limits::default()).unwrap();
            for bits in 0..8 {
                let p = |s| bits & (1 << s) != 0;
                let (stat, v) = dense_eventually(&m, 3, mode, &Limits::default(), p).unwrap();
                assert_eq!(
                    (stat.states, stat.edges),
                    (g.stats().states, g.stats().edges)
                );
                assert_eq!(
                    v == Verdict::Verified,
                    g.eventually(|s| p(*s)) == Verdict::Verified
                );
                if let Verdict::Violated(mut t) = v {
                    let id = |s| g.states().iter().position(|&i| i == s).unwrap();
                    t.start = id(t.start);
                    for h in t.prefix.iter_mut().chain(&mut t.cycle) {
                        assert!(!p(h.0));
                        h.0 = id(h.0);
                    }
                    assert!(!t.cycle.is_empty() && g.replay(&t));
                }
            }
        }
    }
    assert_eq!(
        dense_eventually(&Machine(511), 2, Mode::Terminal, &Limits::default(), |_| {
            true
        }),
        Err(Reason::States)
    );
}
