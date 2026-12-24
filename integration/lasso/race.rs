//! A and B alternate unless `Win`, enabled only at A, is taken. Weak fairness of
//! `Win` allows the alternation forever and strong fairness does not.
use stateright::{Model, temporal::*};
struct Race;
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
enum At {
    A,
    B,
    Goal,
}
#[derive(Clone, Debug, PartialEq)]
enum Do {
    Swap,
    Win,
}
impl Model for Race {
    type State = At;
    type Action = Do;
    fn init_states(&self) -> Vec<At> {
        vec![At::A]
    }
    fn actions(&self, s: &At, out: &mut Vec<Do>) {
        match s {
            At::A => out.extend([Do::Swap, Do::Win]),
            At::B => out.push(Do::Swap),
            At::Goal => {}
        }
    }
    fn next_state(&self, s: &At, a: Do) -> Option<At> {
        Some(match (s, a) {
            (_, Do::Win) => At::Goal,
            (At::A, _) => At::B,
            _ => At::A,
        })
    }
}
