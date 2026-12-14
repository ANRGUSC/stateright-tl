//! Serial and checkpointed benchmark with the same binary tree and leaf loops.
use stateright::{Model, temporal::*};
struct Tree(usize);
impl Model for Tree {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        vec![0]
    }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        out.extend([2 * s + 1, 2 * s + 2].map(|x| if x < self.0 { x } else { *s }));
    }
    fn next_state(&self, _: &usize, a: usize) -> Option<usize> {
        Some(a)
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap();
    assert!(n > 0 && n < usize::MAX / 2);
    let model = Tree(n);
    let p = |s: &usize| 2 * s + 2 >= n;
    let goal = Formula::state("leaf", move |s: &usize| 2 * s + 2 >= n)
        .always()
        .eventually();
    let service = [Fairness::strong("descend", |s, _, t| s != t)];
    let start = std::time::Instant::now();
    let (stats, v) = if args[2] == "dense" {
        dense_eventually(&model, n, Mode::Terminal, &Limits::default(), |s| p(&s)).unwrap()
    } else if args[2] == "ram" {
        let g = Graph::parallel(
            &model,
            Mode::Terminal,
            Limits::default(),
            args[3].parse().unwrap(),
        )
        .unwrap();
        let v = match args.get(4) {
            Some(w) if args.get(5).is_some_and(|s| s == "ltl") => {
                g.check_parallel(&goal, &service, w.parse().unwrap())
            }
            Some(w) => g.parallel_eventually(w.parse().unwrap(), p),
            None => g.eventually(p),
        };
        (g.stats(), v)
    } else {
        let mut g = DiskGraph::explore(
            &model,
            Mode::Terminal,
            Limits::default(),
            &args[2],
            &format!("tree-v1-{n}"),
            4096,
        )
        .unwrap();
        let v = if args.get(3).is_some_and(|x| x == "ltl") {
            g.check(&goal, &service)
        } else {
            g.eventually(p)
        };
        (g.stats(), v)
    };
    assert_eq!((stats.states, stats.edges), (n, 2 * n));
    assert_eq!(v, Verdict::Verified);
    println!(
        "{}",
        serde_json::json!({"verdict":v,"states":n,"edges":2*n,"ms":start.elapsed().as_millis()})
    );
}
