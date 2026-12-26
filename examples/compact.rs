//! Independent clients progress idle -> pending -> acknowledged.
use stateright::{Model, temporal::*};
use std::{hash::Hash, time::Instant};
const N: usize = 11;
trait Phases: Copy + Eq + Hash + Default {
    fn get(self, i: usize) -> u8;
    fn advance(self, i: usize) -> Self;
}
impl Phases for [u8; N] {
    fn get(self, i: usize) -> u8 {
        self[i]
    }
    fn advance(mut self, i: usize) -> Self {
        self[i] += 1;
        self
    }
}
impl Phases for u32 {
    fn get(self, i: usize) -> u8 {
        ((self >> (2 * i)) & 3) as u8
    }
    fn advance(self, i: usize) -> Self {
        self + (1 << (2 * i))
    }
}
struct Clients<S>(S);
impl<S: Phases> Model for Clients<S> {
    type State = S;
    type Action = u8;
    fn init_states(&self) -> Vec<S> {
        vec![self.0]
    }
    fn actions(&self, s: &S, a: &mut Vec<u8>) {
        for i in 0..N {
            if s.get(i) < 2 {
                a.push(i as u8)
            }
        }
    }
    fn next_state(&self, s: &S, a: u8) -> Option<S> {
        Some(s.advance(a as usize))
    }
}
fn build<S: Phases>(m: &Clients<S>, mask: u8, mode: Mode) -> Graph<'_, Clients<S>> {
    let l = Limits::default();
    match mask >> 1 {
        0 => Graph::pilot::<false, false, false>(m, mode, l),
        1 => Graph::pilot::<true, false, false>(m, mode, l),
        2 => Graph::pilot::<false, true, false>(m, mode, l),
        3 => Graph::pilot::<true, true, false>(m, mode, l),
        4 => Graph::pilot::<false, false, true>(m, mode, l),
        5 => Graph::pilot::<true, false, true>(m, mode, l),
        6 => Graph::pilot::<false, true, true>(m, mode, l),
        7 => Graph::pilot::<true, true, true>(m, mode, l),
        8 => Graph::explore(m, mode, l),
        _ => panic!(),
    }
    .unwrap()
}
fn run<S: Phases>(mask: u8) {
    let m = Clients(S::default());
    let start = Instant::now();
    let g = build(&m, mask, Mode::Terminal);
    let build = start.elapsed();
    assert_eq!(g.states().len(), 3usize.pow(N as u32));
    assert_eq!(g.stats().edges, 2 * N * 3usize.pow(N as u32 - 1) + 1);
    assert_eq!(g.stats().depth, 2 * N);
    let done = |s: &S| (0..N).all(|i| s.get(i) == 2);
    assert!(matches!(g.eventually(done), Verdict::Verified));
    let Verdict::Violated(t) = g.invariant(|s| !done(s)) else {
        panic!()
    };
    assert!(g.replay(&t));
    let total = start.elapsed();
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    println!(
        "{mask},{},{},{}",
        build.as_micros(),
        total.as_micros(),
        status
            .lines()
            .find(|s| s.starts_with("VmHWM:"))
            .unwrap()
            .split_whitespace()
            .nth(1)
            .unwrap()
    );
}
fn main() {
    let mask: u8 = std::env::args().nth(1).unwrap().parse().unwrap();
    if mask & 1 == 0 {
        run::<[u8; N]>(mask)
    } else {
        run::<u32>(mask)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn compare<S: Phases>(base: &Graph<Clients<[u8; N]>>, mask: u8) {
        let m = Clients(S::default());
        let g = build(&m, mask, base.mode());
        assert_eq!(base.initial(), g.initial());
        assert_eq!(base.states().len(), g.states().len());
        for (i, s) in g.states().iter().enumerate() {
            assert_eq!(base.states()[i], std::array::from_fn(|j| s.get(j)));
            assert_eq!(base.edges(i).len(), g.edges(i).len());
            for (a, b) in base.edges(i).iter().zip(g.edges(i)) {
                assert_eq!((a.to, a.index, a.action), (b.to, b.index, b.action));
            }
        }
        assert_eq!(
            base.invariant(|s| s[0] != 2),
            g.invariant(|s| s.get(0) != 2)
        );
        assert_eq!(
            base.eventually(|s| s[0] == 2),
            g.eventually(|s| s.get(0) == 2)
        );
    }
    #[test]
    fn all_variants() {
        let m = Clients([0; N]);
        for mode in [Mode::Tlc, Mode::Terminal] {
            let base = build(&m, 16, mode);
            for mask in 0..16 {
                if mask & 1 == 0 {
                    compare::<[u8; N]>(&base, mask)
                } else {
                    compare::<u32>(&base, mask)
                }
            }
        }
    }
}

#[cfg(test)]
mod collision {
    use super::*;
    #[derive(Clone, Eq, PartialEq)]
    struct Key(u8);
    impl Hash for Key {
        fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
            0u8.hash(h)
        }
    }
    struct Chain;
    impl Model for Chain {
        type State = Key;
        type Action = u8;
        fn init_states(&self) -> Vec<Key> {
            vec![Key(0), Key(0), Key(1)]
        }
        fn actions(&self, _: &Key, out: &mut Vec<u8>) {
            out.extend([0, 1, 2])
        }
        fn next_state(&self, s: &Key, a: u8) -> Option<Key> {
            (a != 0 && s.0 < 100).then(|| Key(s.0 + 1))
        }
    }
    #[test]
    fn collisions_parallel_edges_and_limits() {
        for mode in [Mode::Terminal, Mode::Tlc] {
            let g = Graph::pilot::<true, true, true>(&Chain, mode, Limits::default()).unwrap();
            assert_eq!(g.states().len(), 101);
            assert_eq!(g.initial(), &[0, 1]);
            assert_eq!(g.edges(0)[0].index, Some(1));
            assert_eq!(g.edges(0)[1].index, Some(2));
            let query = Formula::state("finish", |s: &Key| s.0 == 100).eventually();
            match g.check(&query, &[]) {
                Verdict::Verified => assert_eq!(mode, Mode::Terminal),
                Verdict::Violated(t) => {
                    assert_eq!(mode, Mode::Tlc);
                    assert!(g.replay(&t))
                }
                v => panic!("{v:?}"),
            }
            for l in [
                Limits {
                    states: Some(4),
                    ..Default::default()
                },
                Limits {
                    edges: Some(3),
                    ..Default::default()
                },
                Limits {
                    depth: Some(1),
                    ..Default::default()
                },
                Limits {
                    bytes: Some(5),
                    ..Default::default()
                },
            ] {
                let reason = Graph::explore(&Chain, mode, l.clone()).err().unwrap();
                assert_eq!(
                    Graph::pilot::<true, true, true>(&Chain, mode, l).err(),
                    Some(reason)
                );
            }
        }
    }
}
