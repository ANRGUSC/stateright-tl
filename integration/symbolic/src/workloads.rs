//! Protocol component models, not whole-stack reachability claims.
//!
//! Pinned upstreams and differential tests are in tests/upstream.py.
//! Raft and Reno use the input encodings from the experimental adaptive SMT
//! study. The hand translations below admit arbitrary event sequences.

use crate::Expr::{Const as C, Input, State as S};
use crate::{Expr, Problem};

pub const NAMES: &[&str] = &["raft", "reno", "ring"];

/// Build a workload with an input alphabet of 1 to 4096 values.
/// A mutant is a negative control injected into the transition, never the check.
pub fn build(name: &str, choices: u64, mutant: bool) -> Result<Problem, String> {
    if !(1..=4096).contains(&choices) {
        return Err("choices must be in 1..=4096".into());
    }
    match name {
        "raft" => Ok(raft(choices, mutant)),
        "reno" => Ok(reno(choices, mutant)),
        "ring" => Ok(ring(choices, mutant)),
        _ => Err(format!(
            "unknown workload {name:?}, expected one of {NAMES:?}"
        )),
    }
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::Eq(a.into(), b.into())
}
fn lt(a: Expr, b: Expr) -> Expr {
    Expr::Lt(a.into(), b.into())
}
fn add(a: Expr, b: Expr) -> Expr {
    Expr::Add(a.into(), b.into())
}
fn pick(cond: Expr, yes: Expr, no: Expr) -> Expr {
    Expr::Ite(cond.into(), yes.into(), no.into())
}
fn not(a: Expr) -> Expr {
    eq(a, C(0))
}
fn all(items: impl IntoIterator<Item = Expr>) -> Expr {
    items
        .into_iter()
        .fold(C(1), |acc, item| pick(item, acc, C(0)))
}

// raft-rs Progress::maybe_update. State = matched, next_idx, paused, bad.
// Input is the acknowledged log index. n + 1 is bounded by 4096.
fn raft(choices: u64, mutant: bool) -> Problem {
    let advanced = lt(S(0), Input);
    let matched = pick(advanced.clone(), Input, S(0));
    let n1 = add(Input, C(1));
    let next = pick(lt(S(1), n1.clone()), n1.clone(), S(1));
    let paused = pick(advanced.clone(), C(mutant.into()), S(2));
    let valid = all([
        eq(matched.clone(), pick(lt(Input, S(0)), S(0), Input)),
        eq(next.clone(), pick(lt(n1.clone(), S(1)), S(1), n1)),
        eq(advanced.clone(), not(eq(matched.clone(), S(0)))),
        eq(paused.clone(), all([S(2), not(advanced)])),
    ]);
    Problem {
        initial: vec![3, 5, 1, 0],
        choices,
        next: vec![matched, next, paused, not(valid)],
        bad: S(3),
    }
}

// smoltcp Reno::on_loss (even) and on_rto (odd). The input divided by
// two is flight size in MSS. No ACKs, MSS changes or receive window changes.
// State = cwnd, ssthresh, fast recovery, RTO recovery, bad. Finite thresholds
// are <= 2047 * 512, so 2^20 represents usize::MAX without aliasing any of
// them. This slice only copies the sentinel or checks equality/lower bounds.
fn reno(choices: u64, mutant: bool) -> Problem {
    let mss = C(1024);
    let floor = C(2048);
    let timeout = Expr::Mod(Input.into(), 2);
    let half = Expr::Mul(Expr::Div(Input.into(), 2).into(), C(512).into());
    let cut = pick(lt(half.clone(), floor.clone()), floor.clone(), half);
    // min(cut, rwnd) + 3 MSS <= 68608, so saturating_add cannot saturate.
    let window = add(
        pick(lt(cut.clone(), C(65536)), cut.clone(), C(65536)),
        C(3072),
    );
    let cwnd = pick(timeout.clone(), mss.clone(), pick(S(2), S(0), window));
    let repeated = if mutant { C(0) } else { S(1) };
    let threshold = pick(
        timeout.clone(),
        pick(S(3), repeated, cut.clone()),
        pick(S(2), S(1), cut),
    );
    let fast = not(timeout.clone());
    let rto = pick(timeout.clone(), C(1), S(3));
    let timeout_ok = all([
        eq(cwnd.clone(), mss.clone()),
        rto.clone(),
        not(fast.clone()),
        pick(S(3), eq(threshold.clone(), S(1)), C(1)),
    ]);
    let unchanged = all([
        eq(cwnd.clone(), S(0)),
        eq(threshold.clone(), S(1)),
        eq(fast.clone(), S(2)),
        eq(rto.clone(), S(3)),
    ]);
    let loss_ok = all([fast.clone(), pick(S(2), unchanged, C(1))]);
    let valid = all([
        not(lt(threshold.clone(), floor)),
        not(lt(cwnd.clone(), mss)),
        pick(timeout, timeout_ok, loss_ok),
    ]);
    Problem {
        initial: vec![2048, 1 << 20, 0, 0, 0],
        choices,
        next: vec![cwnd, threshold, fast, rto, not(valid)],
        bad: S(4),
    }
}

// smoltcp RingBuffer::dequeue_one followed by enqueue_one, starting from
// four zeros. Both succeed, so length is 3 when computing the write index.
// Check the next readable value against a four-element shift queue.
// State = read_at, storage[4], reference FIFO[4].
fn ring(choices: u64, mutant: bool) -> Problem {
    let advance = Expr::Mod(add(S(0), C(1)).into(), 4);
    let read = if mutant {
        pick(eq(S(0), C(3)), C(1), advance)
    } else {
        advance
    };
    let write = Expr::Mod(add(read.clone(), C(3)).into(), 4);
    let mut next = vec![read];
    for i in 0..4 {
        next.push(pick(eq(write.clone(), C(i)), Input, S(1 + i as usize)));
    }
    next.extend([S(6), S(7), S(8), Input]);
    let head = (0..3).fold(S(4), |rest, i| {
        pick(eq(S(0), C(i)), S(1 + i as usize), rest)
    });
    Problem {
        initial: vec![0; 9],
        choices,
        next,
        bad: not(eq(head, S(5))),
    }
}
