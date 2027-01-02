// Benchmark clean models only. Check postconditions on generation, including
// the last layer skipped by BfsChecker at target_max_depth.
use stateright::{BfsChecker, Model, Property, Specification, Status, StopReason};
struct Native<const N: usize> {
    init: [u64; N],
    choices: u64,
    step: fn([u64; N], u64) -> [u64; N],
}
impl<const N: usize> Model for Native<N> {
    type State = [u64; N];
    type Action = u64;
    fn init_states(&self) -> Vec<Self::State> {
        vec![self.init]
    }
    fn actions(&self, _: &Self::State, out: &mut Vec<u64>) {
        out.extend(0..self.choices)
    }
    fn next_state(&self, s: &Self::State, i: u64) -> Option<Self::State> {
        Some((self.step)(*s, i))
    }
}
impl<const N: usize> Native<N> {
    fn run(&self, k: usize) {
        // The always predicate keeps exploration active. The postconditions
        // below abort this timing control on the first invalid transition.
        let props = [Property::always("control", &|_: &[u64; N]| true)];
        let report = BfsChecker::default()
            .threads(1)
            .target_max_depth(k + 1)
            .check(self, &Specification::new(&props));
        assert!(matches!(
            report.status(),
            Status::Exhaustive | Status::Incomplete(StopReason::DepthLimit)
        ));
        println!("{}", report.unique_state_count());
    }
}

fn main() {
    let a: Vec<_> = std::env::args().collect();
    let choices = a[2].parse().unwrap();
    let k = a[3].parse().unwrap();
    match a[1].as_str() {
        "raft" => Native {
            init: [3, 5, 1],
            choices,
            step: |[m, n, p], i| {
                let mut r = Progress {
                    matched: m,
                    next_idx: n,
                    paused: p != 0,
                };
                let advanced = r.maybe_update(i);
                assert_eq!(advanced, i > m);
                assert_eq!(r.matched, m.max(i));
                assert_eq!(r.next_idx, n.max(i + 1));
                assert_eq!(r.paused, p != 0 && !advanced);
                [r.matched, r.next_idx, r.paused as u64]
            },
        }
        .run(k),
        "reno" => Native {
            init: [2048, usize::MAX as u64, 0, 0],
            choices,
            step: |[c, t, f, r], i| {
                let mut tcp = Reno::new();
                tcp.cwnd = c as usize;
                tcp.ssthresh = t as usize;
                tcp.in_fast_recovery = f != 0;
                tcp.in_rto_recovery = r != 0;
                let flight = (i / 2) as usize * 1024;
                if i % 2 == 0 {
                    tcp.on_loss((), flight);
                    assert!(tcp.in_fast_recovery);
                    if f != 0 {
                        assert_eq!(
                            (tcp.cwnd, tcp.ssthresh, tcp.in_rto_recovery),
                            (c as usize, t as usize, r != 0)
                        )
                    }
                } else {
                    tcp.on_rto((), flight);
                    assert!(tcp.in_rto_recovery && !tcp.in_fast_recovery);
                    assert_eq!(tcp.cwnd, 1024);
                    if r != 0 {
                        assert_eq!(tcp.ssthresh, t as usize)
                    }
                }
                assert!(tcp.cwnd >= 1024 && tcp.ssthresh >= 2048);
                [
                    tcp.cwnd as u64,
                    tcp.ssthresh as u64,
                    tcp.in_fast_recovery as u64,
                    tcp.in_rto_recovery as u64,
                ]
            },
        }
        .run(k),
        "ring" => Native {
            init: [0; 9],
            choices,
            step: |s, i| {
                let mut q = RingBuffer {
                    storage: [s[1], s[2], s[3], s[4]],
                    read_at: s[0] as usize,
                    length: 4,
                };
                assert_eq!(*q.dequeue_one().unwrap(), s[5]);
                *q.enqueue_one().unwrap() = i;
                let [a, b, c, d] = q.storage;
                assert_eq!(q.storage[q.read_at], s[6]);
                [q.read_at as u64, a, b, c, d, s[6], s[7], s[8], i]
            },
        }
        .run(k),
        _ => panic!("unknown control"),
    }
}
