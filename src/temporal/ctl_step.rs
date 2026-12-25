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

/// The stack selects the current reverse row. Each call to predecessor
/// consumes one edge of that row, including repeated parallel edges.
pub trait Storage {
    fn pop(&mut self) -> bool;
    fn poll(&mut self) -> bool;
    fn predecessor(&mut self) -> Option<usize>;
    fn read(&self, pred: usize) -> (bool, bool, usize, usize);
    fn wait(&mut self, pred: usize, left: usize);
    fn push(&mut self, pred: usize, order: usize);
}

fn scan<S: Storage>(storage: &mut S) {
    while let Some(pred) = storage.predecessor() {
        let (marked, allowed, needed, discovery) = storage.read(pred);
        match tick(marked, allowed, needed, discovery) {
            Update::Skip => (),
            Update::Wait(left) => storage.wait(pred, left),
            Update::Push(order) => storage.push(pred, order),
        }
    }
}

pub fn drive<S: Storage>(storage: &mut S) -> bool {
    while storage.pop() {
        if !storage.poll() {
            return false;
        }
        scan(storage);
    }
    true
}
