//! Last reported integer x. In each tick the source moves at most one unit.
use srtl_epistemic::{common, everyone, know};
use std::time::Instant;
fn main() {
    for age in 0..=5usize {
        let mut view = vec![];
        let mut p = vec![];
        for x in 0..=10usize {
            for y in x.saturating_sub(age)..=(x + age).min(10) {
                view.push(x);
                p.push(y >= 5);
            }
        }
        let yes = know(&view, &p);
        let no = know(&view, &p.iter().map(|x| !*x).collect::<Vec<_>>());
        let count = (0..p.len()).filter(|&i| yes[i] || no[i]).count();
        assert_eq!(
            count,
            (0..p.len())
                .filter(|&i| view[i] >= 5 + age || view[i] + age < 5)
                .count()
        );
        println!(
            "age {age}: {count}/{} states determine the threshold",
            p.len()
        );
    }
    for n in [10000, 100000, 1000000] {
        let v: Vec<Vec<usize>> = (0..3)
            .map(|j| (0..n).map(|i| (i + j) / 4).collect())
            .collect();
        let p: Vec<_> = (0..n).map(|i| i != 0).collect();
        for (name, f) in [
            ("E", everyone as fn(&[Vec<usize>], &[bool]) -> Vec<bool>),
            ("C", common),
        ] {
            let mut times = vec![];
            for _ in 0..7 {
                let start = Instant::now();
                let result = f(&v, &p);
                times.push(start.elapsed().as_micros());
                if name == "C" {
                    assert!(!result.iter().any(|&x| x));
                } else {
                    assert_eq!(result.iter().filter(|&&x| x).count(), n - 4);
                }
            }
            times.sort();
            println!("{n} {name}: {} us median", times[3]);
        }
    }
}
