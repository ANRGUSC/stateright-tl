//! Adapter for the direct-read configuration. No cached messages or timers.
use stabilizing_ring::transition::next_register;
use stateright::Model;

pub type State = [u16; 3];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Activate(usize),
    ResetB,
}

pub fn apply(s: &State, step: Step) -> Option<State> {
    let mut next = *s;
    match step {
        Step::Activate(i) => {
            let predecessor = s[(i + 2) % 3];
            next[i] = next_register(i == 0, s[i], predecessor, 3)?;
        }
        Step::ResetB if s[1] != 0 => next[1] = 0,
        Step::ResetB => return None,
    }
    Some(next)
}

pub fn owners(s: &State) -> Vec<usize> {
    (0..3)
        .filter(|&i| apply(s, Step::Activate(i)).is_some())
        .collect()
}

pub fn legitimate(s: &State) -> bool {
    owners(s).len() == 1
}

pub struct Ring {
    pub resets: bool,
}

impl Model for Ring {
    type State = State;
    type Action = Step;
    fn init_states(&self) -> Vec<State> {
        (0..27).map(|i| [i / 9, i / 3 % 3, i % 3]).collect()
    }
    fn actions(&self, s: &State, out: &mut Vec<Step>) {
        out.extend(owners(s).into_iter().map(Step::Activate));
        if self.resets && s[1] != 0 {
            out.push(Step::ResetB);
        }
    }
    fn next_state(&self, s: &State, a: Step) -> Option<State> {
        if !self.resets && a == Step::ResetB {
            return None;
        }
        apply(s, a)
    }

    #[cfg(not(feature = "tl"))]
    fn properties(&self) -> Vec<stateright::Property<Self>> {
        use stateright::Property;
        let mut tests = vec![Property::eventually("arrival", |_, s| legitimate(s))];
        #[cfg(feature = "pr")]
        tests.push(Property::leads_to(
            "recurrence",
            |_, _| true,
            |_, s| legitimate(s),
        ));
        tests.push(Property::always("valid", |_, s: &State| {
            s.iter().all(|x| *x < 3)
        }));
        tests
    }
}
