#[path = "../consensus/export.rs"]
mod export;
use serde_json::json;
use srtl_symbolic::{Backend, Options, Verdict, graph::Graph};
use stateright::Model;

struct Cycle;
impl Model for Cycle {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> {
        vec![0, 0, 4]
    }
    fn actions(&self, s: &usize, a: &mut Vec<usize>) {
        a.extend([*s, (*s + 1) % 5, 10, 11]);
    }
    fn next_state(&self, _: &usize, a: usize) -> Option<usize> {
        (a != 11).then_some(a)
    }
    fn within_boundary(&self, s: &usize) -> bool {
        *s != 10
    }
}

#[test]
fn bounded_export_and_cross_check() {
    let dir = tempfile::tempdir().unwrap();
    let f = dir.path().join("graph.json");
    assert!(export::write(&Cycle, 3, 2, &f, |s| *s == 3).is_err());
    assert!(!f.exists());
    export::write(&Cycle, 3, 5, &f, |s| *s == 3).unwrap();
    let v: serde_json::Value = serde_json::from_slice(&std::fs::read(f).unwrap()).unwrap();
    assert_eq!(v["native"], json!([0, 2, 3, 4]));
    let mut g = Graph::parse(v).unwrap();
    assert_eq!(g.initial, vec![0, 1]);
    for backend in [Backend::Bfs, Backend::Auto, Backend::Manyan, Backend::Z3] {
        let opt = Options {
            backend,
            ..Options::default()
        };
        if backend == Backend::Manyan && opt.manyan.is_none()
            || backend == Backend::Z3 && opt.z3.is_none()
        {
            continue;
        }
        g.depth = 2;
        assert_eq!(g.check(&opt).verdict, Verdict::SafeThrough(2));
        g.depth = 3;
        assert_eq!(g.check(&opt).verdict, Verdict::Violation(vec![0, 2, 3, 4]));
    }
}

#[test]
fn rejects_missing_frontier_and_invalid_ids() {
    for v in [
        json!(23),
        json!({}),
        json!({"initial":[0],"edges":[[1],[]],"bad":[false,true],"expanded":1,"depth":2}),
        json!({"initial":[0],"edges":[[1]],"bad":[false],"expanded":1,"depth":1}),
    ] {
        assert!(Graph::parse(v).is_err())
    }
}
