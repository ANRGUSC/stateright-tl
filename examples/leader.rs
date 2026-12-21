//! Two proposers preempt each other, as in Paxos. A failure detector may
//! change its mind about the leader for a while and then settle. Nobody can
//! promise progress before it settles. Is progress **inevitable** once it does?
//!
//! That is `AG EF A GF decided` with fair scheduling. The outer question is
//! about possibility, the inner one about every fair future.
use stateright::{Model, temporal::*};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct State {
    leader: u8,
    settled: bool,
    /// Proposer holding the latest promise
    promised: Option<u8>,
    decided: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    Suspect,
    Settle,
    Prepare(u8),
    Accept(u8),
}

struct Proposers {
    /// Only the current leader starts a ballot.
    defer: bool,
}

impl Model for Proposers {
    type State = State;
    type Action = Step;
    fn init_states(&self) -> Vec<State> {
        vec![State {
            leader: 0,
            settled: false,
            promised: None,
            decided: false,
        }]
    }
    fn actions(&self, s: &State, out: &mut Vec<Step>) {
        if !s.settled {
            out.extend([Step::Suspect, Step::Settle]);
        }
        for i in 0..2 {
            if s.promised == Some(i) {
                out.push(Step::Accept(i));
            } else if !self.defer || s.leader == i {
                out.push(Step::Prepare(i));
            }
        }
    }
    fn next_state(&self, s: &State, step: Step) -> Option<State> {
        let mut t = s.clone();
        match step {
            Step::Suspect => t.leader = 1 - s.leader,
            Step::Settle => t.settled = true,
            Step::Prepare(i) => {
                t.promised = Some(i);
                t.decided = false;
            }
            Step::Accept(_) => {
                t.promised = None;
                t.decided = true;
            }
        }
        Some(t)
    }
}

/// Every proposer keeps running. Nothing is assumed about the detector.
fn scheduling() -> Vec<Fairness<State, Step>> {
    (0..2)
        .flat_map(|i| {
            [Step::Prepare(i), Step::Accept(i)].map(|step| {
                Fairness::weak(
                    format!("{step:?}"),
                    move |_: &State, a: &Step, _: &State| *a == step,
                )
            })
        })
        .collect()
}

/// Answers to: progress always possible, progress inevitable at once,
/// inevitable progress always attainable without and with fairness.
fn answers(model: &Proposers) -> [bool; 4] {
    let g = Graph::explore(model, Mode::Tlc, Limits::default()).unwrap();
    let fair = scheduling();
    let progress = CtlStar::state("decided", |s: &State| s.decided)
        .eventually()
        .always();
    let attainable = |p: CtlStar<State>| p.eventually().exists().always().forall();
    let inevitable = attainable(progress.clone().forall());
    let result = [
        g.always_reachable(|s| s.decided),
        g.check(
            &Formula::state("decided", |s: &State| s.decided)
                .eventually()
                .always(),
            &fair,
        ),
        g.check_ctl_star(&inevitable),
        g.check_fair_ctl_star(&inevitable, &fair),
    ];
    // Show how a settled system can still fail.
    let settled = g.states().iter().position(|s| s.settled).unwrap();
    match g.ctl_star_witness(&!progress, &fair, settled).unwrap() {
        None => println!("Once settled, every fair run keeps deciding."),
        Some(w) => println!(
            "Once settled, a fair run can still stop deciding.\n{}",
            g.display(&w.trace).unwrap()
        ),
    }
    result.map(|v| match v {
        Verdict::Verified => true,
        Verdict::Violated(_) => false,
        v => panic!("{v:?}"),
    })
}

fn experiment() {
    for (defer, last) in [(false, false), (true, true)] {
        println!("\nProposers defer to the leader: {defer}");
        let [possible, now, unfair, fair] = answers(&Proposers { defer });
        println!("Progress is always possible (AG EF)           {possible}");
        println!("Progress is inevitable from the start (LTL)   {now}");
        println!("Inevitability is attainable, no fairness      {unfair}");
        println!("Inevitability is attainable, fair scheduling  {fair}");
        // The first three questions cannot tell the two designs apart.
        assert_eq!([possible, now, unfair, fair], [true, false, false, last]);
    }
}

fn main() {
    experiment();
}

#[test]
fn only_fair_branching_time_separates_the_designs() {
    experiment();
}
