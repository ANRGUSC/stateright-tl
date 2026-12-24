//! Counter transition for one reverse edge, extracted with the LTL kernel.
//! A state enters the stack at most once. Every stack insertion here is a
//! discovery of a previously unmarked non-goal.

pub enum Update {
    Skip,
    Wait(usize),
    Push(usize),
}

pub fn threshold(all: bool, degree: usize) -> usize {
    if all { degree } else { 1 }
}

pub fn tick(marked: bool, allowed: bool, needed: usize, discovery: usize) -> Update {
    if marked || !allowed {
        return Update::Skip;
    }
    let remaining = needed - 1;
    if remaining == 0 {
        Update::Push(discovery + 1)
    } else {
        Update::Wait(remaining)
    }
}
