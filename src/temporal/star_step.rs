//! One fair CTL* batch decision, shared with the Lean translation.
//! The graph roots are exactly the unresolved states. The formula is
//! the negation of the existential query after nested labeling.
use super::kernel::{Class, Formula, Graph, Limits, Outcome, Poll, Trace, refute, refutes};

pub enum Request {
    Search,
    Residual,
    Replay(Trace),
}

pub enum Reply {
    Finish,
    Found(Trace),
    BadWitness,
    MissingWitness,
    Stopped,
    Internal,
}

/// Residual search checks that no positive witness was omitted. Its
/// counterexamples are evidence errors, never new labels.
pub fn step<P: Poll>(
    g: &Graph,
    fair: &Vec<Class>,
    negated: &Formula,
    lim: &Limits,
    poll: &mut P,
    request: Request,
) -> Reply {
    match request {
        Request::Replay(t) => {
            if refutes(g, fair, negated, &t) {
                Reply::Found(t)
            } else {
                Reply::BadWitness
            }
        }
        Request::Search => match refute(g, fair, negated, lim, poll) {
            Outcome::Verified => Reply::Finish,
            Outcome::Violated(t) => Reply::Found(t),
            Outcome::Stopped => Reply::Stopped,
            _ => Reply::Internal,
        },
        Request::Residual => match refute(g, fair, negated, lim, poll) {
            Outcome::Verified => Reply::Finish,
            Outcome::Violated(_) => Reply::MissingWitness,
            Outcome::Stopped => Reply::Stopped,
            _ => Reply::Internal,
        },
    }
}

/// Host operations for the unresolved roots, result labels and trace stream.
pub trait Batch {
    fn empty(&self) -> bool;
    fn query(&mut self) -> Reply;
    fn record(&mut self, t: Trace) -> bool;
}

/// A successful batch always returns Finish. A failed query or root
/// update exits before the host can publish any labels.
pub fn run<B: Batch>(batch: &mut B) -> Reply {
    while !batch.empty() {
        match batch.query() {
            Reply::Found(t) => {
                if !batch.record(t) {
                    return Reply::Internal;
                }
            }
            other => return other,
        }
    }
    Reply::Finish
}
