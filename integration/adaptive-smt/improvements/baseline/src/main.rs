//! The published models with depth removed from the state and, where IDs are
//! interchangeable, states canonicalized. See README.md.
mod free;
mod verify;
use free::{Base, Canon};

/// Bits `from..from+count`.
fn ones(from: u32, count: u32) -> u32 {
    ((1 << count) - 1) << from
}

/// ack, allocation, queue, monitor, lock
#[allow(dead_code)]
mod engine {
    use super::{ones, Base, Canon};
    include!(concat!(env!("OUT_DIR"), "/engine.rs"));

    pub fn case(name: &str, n: u32, depth: u32, mutant: bool) -> impl Base {
        let kind = match name {
            "ack" => Kind::Ack,
            "allocation" => Kind::Allocation,
            "queue" => Kind::Queue,
            "monitor" => Kind::Monitor,
            "lock" => Kind::Lock,
            _ => panic!("unknown model"),
        };
        assert!((1..=16).contains(&n));
        // Same phase graph as the published main().
        let monitor = (0..=n)
            .map(|d| match d {
                0 => vec![(0, 0), (1, n)],
                _ => vec![(0, d - 1)],
            })
            .collect();
        Case {
            kind,
            n,
            depth,
            mutant,
            monitor,
        }
    }
    impl Base for Case {
        fn strip(s: &mut State) {
            s.d = 0;
        }
        fn ok(&self, s: &State) -> bool {
            self.bad(s.phase, s.data) == 0
        }
        fn symmetric(&self) -> bool {
            matches!(self.kind, Kind::Ack | Kind::Allocation | Kind::Lock)
        }
        // ID i owns bit i of x and of y. Sort the (x, y) bit pairs.
        fn canon(s: &mut State, how: Canon) {
            let [x, y, z] = s.data;
            assert_eq!(z, 0);
            let (both, only_x, only_y) = (
                (x & y).count_ones(),
                (x & !y).count_ones(),
                (y & !x).count_ones(),
            );
            s.data = match how {
                Canon::On => [
                    ones(0, both + only_x),
                    ones(0, both) | ones(both + only_x, only_y),
                    0,
                ],
                // Wrong on purpose: forgets which x and y bits share an ID.
                Canon::Broken => [ones(0, both + only_x), ones(0, both + only_y), 0],
            };
        }
    }
}

/// Raft progress and TCP Reno, extracted from upstream
#[allow(dead_code)]
mod native {
    use super::{Base, Canon};
    include!(concat!(env!("OUT_DIR"), "/native.rs"));

    pub fn case(name: &str, size: u32, depth: u32, mutant: bool) -> impl Base {
        case_of(name, size, depth, mutant)
    }
    /// `case` with its concrete type, for `direct`.
    fn case_of(name: &str, size: u32, depth: u32, mutant: bool) -> Case {
        Case {
            raft: match name {
                "raft" => true,
                "reno" => false,
                _ => panic!("unknown model"),
            },
            size,
            depth,
            mutant,
        }
    }
    impl Base for Case {
        fn strip(s: &mut State) {
            s.depth = 0;
        }
        fn ok(&self, s: &State) -> bool {
            !s.bad
        }
        fn symmetric(&self) -> bool {
            false
        }
        fn canon(_: &mut State, _: Canon) {
            unreachable!("no interchangeable IDs")
        }
    }
    pub mod direct;
}

/// Malachite vote tally, over the real VoteCount
#[allow(dead_code)]
mod tally {
    use super::{Base, Canon};
    include!(concat!(env!("OUT_DIR"), "/tally.rs"));

    pub fn case<const V: usize>(depth: u32, wrong: bool) -> impl Base {
        let depth = depth.try_into().unwrap();
        Tally::<V> { wrong, depth }
    }
    impl<const V: usize> Base for Tally<V> {
        fn strip(s: &mut State<V>) {
            s.depth = 0;
        }
        fn ok(&self, s: &State<V>) -> bool {
            safe(s, self.wrong)
        }
        fn symmetric(&self) -> bool {
            true
        }
        // Validators have unit weight, so the weights per value do not change.
        fn canon(s: &mut State<V>, how: Canon) {
            let seen = &s.tally.validator_addresses;
            assert!(seen.iter().all(|a| (a.0 as usize) < V));
            let mut each: [(u8, bool); V] =
                std::array::from_fn(|v| (s.first[v], seen.contains(&Addr(v as u8))));
            each.sort_unstable_by(|a, b| b.cmp(a));
            s.first = each.map(|e| e.0);
            // Broken on purpose: leaves the addresses in the old order.
            if how == Canon::On {
                s.tally.validator_addresses = (0..V as u8)
                    .filter(|&v| each[v as usize].1)
                    .map(Addr)
                    .collect();
            }
        }
    }
}

/// `with_model!(name, n, depth, mutant, |m| expression over m: impl Base)`
macro_rules! with_model {
    ($name:expr, $n:expr, $depth:expr, $mutant:expr, |$m:ident| $body:expr) => {
        match ($name, $n) {
            ("raft" | "reno", n) => {
                let $m = native::case($name, n, $depth, $mutant);
                $body
            }
            ("malachite", 4) => {
                let $m = tally::case::<4>($depth, $mutant);
                $body
            }
            ("malachite", 5) => {
                let $m = tally::case::<5>($depth, $mutant);
                $body
            }
            ("malachite", 8) => {
                let $m = tally::case::<8>($depth, $mutant);
                $body
            }
            ("malachite", 9) => {
                let $m = tally::case::<9>($depth, $mutant);
                $body
            }
            ("malachite", 10) => {
                let $m = tally::case::<10>($depth, $mutant);
                $body
            }
            ("malachite", 12) => {
                let $m = tally::case::<12>($depth, $mutant);
                $body
            }
            ("malachite", _) => panic!("unsupported validator count"),
            (name, n) => {
                let $m = engine::case(name, n, $depth, $mutant);
                $body
            }
        }
    };
}
pub(crate) use with_model;

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "verify" {
        return verify::all();
    }
    // VARIANT MODEL N DEPTH MUTANT THREADS
    let num = |i: usize| args[i].parse::<u32>().unwrap();
    let (n, depth, mutant, threads) = (num(3), num(4), num(5) == 1, num(6) as usize);
    if args[1] == "direct" {
        assert_eq!(threads, 1);
        let answer = match args[2].as_str() {
            "raft" => free::run_direct(native::direct::raft(n, mutant, true)),
            "reno" => free::run_direct(native::direct::reno(n, mutant, true)),
            _ => panic!("raft and reno only"),
        };
        return println!("{answer}");
    }
    let answer = with_model!(args[2].as_str(), n, depth, mutant, |m| free::run(
        &args[1], m, depth, threads
    ));
    println!("{answer}");
}
