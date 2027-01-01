//! Integration regressions for pinned SRTL research/query-plans.
use stateright::{Model, temporal::{Fairness, Formula, Graph, Limits, Mode, Reason, Verdict}};

// Same transitions and order as LtlRequest in core/ltl_tests.blood.
struct Request;
impl Model for Request {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> { vec![0] }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        match *s {
            0 => out.extend([1, 2]),
            1 => out.push(0),
            _ => (),
        }
    }
    fn next_state(&self, _: &usize, action: usize) -> Option<usize> { Some(action) }
}

type Class = Fairness<usize, usize>;
type Property = Formula<usize, usize>;

fn violates(g: &Graph<'_, Request>, p: &Property, fs: &[Class]) {
    let Verdict::Violated(t) = g.check_planned(p, fs) else {
        panic!("expected a counterexample");
    };
    assert!(g.replay(&t) && g.fair(&t, fs));
    assert_eq!(g.holds(&t, p), Some(false));
}

#[test]
fn enabled_override_excludes_bad_terminal_and_can_exclude_every_run() {
    for mode in [Mode::Terminal, Mode::Tlc] {
        let g = Graph::explore(&Request, mode, Limits::default()).unwrap();
        let safe = Property::state("not finished", |s| *s != 2);
        let avoid = Property::step("avoid finish", |_, a, _| a != Some(&2));
        for strong in [false, true] {
            // Explicit enabling at the terminal with no matching edge makes
            // all paths entering it unfair. Repeated retry remains fair.
            let obligation = || if strong {
                Class::strong("absent", |_, _, _| false)
            } else {
                Class::weak("absent", |_, _, _| false)
            };
            let only_retry = [obligation().enabled(|s| *s == 2)];
            let impossible = [obligation().enabled(|_| true)];
            for p in [
                safe.clone().always(),
                safe.clone().and(Property::constant(true)).always(),
                !(!safe.clone()).eventually(),
                avoid.clone(),
                avoid.clone().always(),
            ] {
                violates(&g, &p, &[]);
                assert_eq!(g.check_planned(&p, &only_retry), Verdict::Verified);
                assert_eq!(g.check_research(&p, &only_retry), Verdict::Verified);
                assert_eq!(g.check_planned(&p, &impossible),
                           Verdict::Inconclusive(Reason::NoFairBehavior));
            }
        }
    }
}

#[test]
fn completion_can_require_a_different_extension_and_change_liveness() {
    let terminal = Graph::explore(&Request, Mode::Terminal, Limits::default()).unwrap();
    let tlc = Graph::explore(&Request, Mode::Tlc, Limits::default()).unwrap();
    let done = Property::state("finished", |s| *s == 2).eventually();
    let never_retry = Property::state("no retries", |s| *s != 1).always();
    let weak = [Class::weak("complete", |_, a, _| *a == 2)];
    let strong = [Class::strong("complete", |_, a, _| *a == 2)];
    violates(&terminal, &done, &[]);
    violates(&terminal, &done, &weak);
    assert_eq!(terminal.check_planned(&done, &strong), Verdict::Verified);
    violates(&terminal, &never_retry, &strong);
    violates(&tlc, &done, &strong);
    let progress = [
        Class::strong("complete", |_, a, _| *a == 2),
        Class::weak("real progress", |_, _, _| true),
    ];
    assert_eq!(tlc.check_planned(&done, &progress), Verdict::Verified);
    let limits = Limits { product_nodes: Some(0), ..Limits::default() };
    let limited = Graph::explore(&Request, Mode::Terminal, limits).unwrap();
    assert_eq!(limited.check_planned(&never_retry, &strong),
               Verdict::Inconclusive(Reason::Product));
}
