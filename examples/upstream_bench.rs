use stateright::{BfsChecker, Model, Property, Specification};
use std::{
    io::{self, Read},
    time::Instant,
};
enum Work {
    Table(Vec<Vec<usize>>),
    Ring(usize),
    Chain(usize),
}
impl Model for Work {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        vec![0]
    }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        match self {
            Self::Table(rows) => out.extend(0..rows[*s].len()),
            Self::Chain(n) => {
                if s < n {
                    out.extend([*s, *s + 1])
                }
            }
            Self::Ring(n) => {
                let p = s >> n;
                let mask = (1 << n) - 1;
                let b = s & mask;
                out.push((((p + 1) % n) << n) | (b & !(1 << p)));
                for j in 0..*n {
                    if b >> j & 1 == 0 {
                        out.push(s | (1 << j))
                    }
                }
            }
        }
    }
    fn next_state(&self, s: &usize, a: &usize) -> Option<usize> {
        Some(match self {
            Self::Table(r) => r[*s][*a],
            _ => *a,
        })
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: usize = args[2].parse().unwrap();
    let mut safe = vec![true; n];
    let model = match args[1].as_str() {
        "native13" => Work::Ring(13),
        "native15" => Work::Ring(15),
        "chain" => Work::Chain(n - 1),
        _ => {
            let mut input = String::new();
            io::stdin().read_to_string(&mut input).unwrap();
            let mut it = input
                .split_whitespace()
                .map(|s| s.parse::<usize>().unwrap());
            assert_eq!(it.next(), Some(n));
            let mut rows = Vec::with_capacity(n);
            for bit in &mut safe {
                *bit = it.next().unwrap() == 1;
                let d = it.next().unwrap();
                rows.push(it.by_ref().take(d).collect())
            }
            assert!(it.next().is_none());
            Work::Table(rows)
        }
    };
    let ok = |s: &usize| safe[*s];
    let target = |s: &usize| *s == n - 1;
    let properties = [
        Property::always("complete", &|_| true),
        Property::always("safe", &ok),
        Property::sometimes("target", &target),
    ];
    let spec = Specification::new(&properties);
    let start = Instant::now();
    let r = BfsChecker::default()
        .threads(args[3].parse().unwrap())
        .check(&model, &spec);
    let elapsed = start.elapsed().as_nanos();
    assert_eq!(r.unique_state_count(), n);
    assert_eq!(r.discovery("safe").is_some(), safe.contains(&false));
    let mut lengths = Vec::new();
    for name in ["target", "safe"] {
        if let Some(p) = r.discovery(name) {
            let mut state = 0;
            let mut len = 0;
            for a in p.actions() {
                state = model.next_state(&state, a).unwrap();
                len += 1;
            }
            assert_eq!(state, *p.last_state());
            assert!(if name == "target" {
                target(&state)
            } else {
                !ok(&state)
            });
            lengths.push(len)
        } else {
            assert_eq!(name, "safe");
            lengths.push(0)
        }
    }
    println!(
        "{} {} {} {} {} {}",
        elapsed,
        r.unique_state_count(),
        r.state_count(),
        r.max_depth(),
        lengths[0],
        lengths[1]
    );
}
