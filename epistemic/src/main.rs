//! Exhaustive G checks by reachability. Deadlocks stutter. Traces show initial
//! choices and message deliveries. Observations are current memory, without clocks.
use srtl_epistemic::{common, everyone, know, witness};

struct Row {
    trace: String,
    view: [usize; 2],
    safe: bool,
    target: bool,
    fact: bool,
}

// Tiny BFS. Keep the first (shortest) trace to each distinct state.
fn explore<S: Copy + Eq>(
    mut queue: Vec<(S, String)>,
    successors: impl Fn(S) -> Vec<(S, String)>,
    observe: impl Fn(S, String) -> Row,
) -> Vec<Row> {
    let mut rows = vec![];
    while rows.len() < queue.len() {
        let (state, trace) = queue[rows.len()].clone();
        for (next, label) in successors(state) {
            if !queue.iter().any(|(seen, _)| next == *seen) {
                queue.push((next, format!("{trace} -> {label}")));
            }
        }
        rows.push(observe(state, trace));
    }
    rows
}

// A chooses the plan. B receives it, A receives an acknowledgement,
// B receives confirmation. Dropping the acknowledgement ends delivery.
// The fact is "B received the plan", and the target is completion of
// the exchange for a delivered plan. Safety forbids a spurious ack.
fn generals(drop_ack: bool) -> Vec<Row> {
    explore(
        vec![((false, 0), "hold".into()), ((true, 0), "attack".into())],
        |(plan, n)| {
            if n == 3 || (drop_ack && n == 1) {
                return vec![];
            }
            vec![(
                (plan, n + 1),
                ["deliver plan", "deliver ack", "deliver confirmation"][n].into(),
            )]
        },
        |(plan, n), trace| {
            let ack = n >= 2;
            let received = n >= 1;
            Row {
                trace,
                view: [
                    2 * usize::from(plan) + usize::from(ack),
                    if received {
                        1 + 2 * usize::from(plan) + usize::from(n == 3)
                    } else {
                        0
                    },
                ],
                safe: !ack || received,
                target: n == if drop_ack { 1 } else { 3 },
                fact: received,
            }
        },
    )
}

// All subsets of two recipients in both delivery orders. Zero means pending.
fn deliveries(
    choice: usize,
    replies: [usize; 2],
    message: usize,
) -> Vec<((usize, [usize; 2]), String)> {
    let mut next = vec![];
    for i in 0..2 {
        if replies[i] == 0 {
            let mut updated = replies;
            updated[i] = message;
            next.push(((choice, updated), format!("P{i} receives {message}")));
        }
    }
    next
}

// The coordinator has collected both votes. 1 = abort, 2 = commit.
// The forgetful participant retains its vote and a completion bit, while
// the external audit log (in the global state) retains the actual outcome.
fn commit(forget: bool, premature: bool) -> Vec<Row> {
    explore(
        (0..4)
            .map(|v| ((v, [0, 0]), format!("votes={v:02b}")))
            .collect(),
        |(v, r)| {
            deliveries(
                v,
                r,
                if v == 3 || (premature && v == 1) {
                    2
                } else {
                    1
                },
            )
        },
        |(v, r), trace| Row {
            trace,
            view: std::array::from_fn(|i| {
                3 * ((v >> i) & 1)
                    + if forget && i == 0 {
                        usize::from(r[i] != 0)
                    } else {
                        r[i]
                    }
            }),
            safe: (!r.contains(&2) || v == 3) && !(r.contains(&1) && r.contains(&2)),
            target: r == [2, 2],
            fact: v == 3,
        },
    )
}

// A single election authority announces winner 1 or 2 to two observers.
// In the mutation observer 0 receives only "election complete". The
// authority's send log retains the intended winner. Safety checks that
// any concrete identities stored by observers agree with the winner.
fn election(blind: bool) -> Vec<Row> {
    explore(
        (1..=2)
            .map(|w| ((w, [0, 0]), format!("winner={w}")))
            .collect(),
        |(w, r)| deliveries(w, r, w),
        |(w, r), trace| {
            let view = [if blind && r[0] != 0 { 3 } else { r[0] }, r[1]];
            Row {
                trace: if blind {
                    trace.replace(&format!("P0 receives {w}"), "P0 receives done")
                } else {
                    trace
                },
                view,
                safe: view.iter().all(|&id| id == 0 || id == 3 || id == w),
                target: !r.contains(&0),
                fact: w == 1,
            }
        },
    )
}

// Report failures of G safe, G(target -> K0 fact), G(target -> E fact)
// and G(target -> C fact). For election check both values of the winner,
// i.e. each operator must establish the actual identity.
fn check(name: &str, rows: Vec<Row>, both: bool) -> [usize; 4] {
    let views: Vec<Vec<_>> = (0..2)
        .map(|i| rows.iter().map(|r| r.view[i]).collect())
        .collect();
    let mut bad = [rows.iter().filter(|r| !r.safe).count(), 0, 0, 0];
    let mut pair = None;
    let mut targets = 0;
    for value in [true, false] {
        if !both && !value {
            break;
        }
        let p: Vec<_> = rows.iter().map(|r| r.fact == value).collect();
        let k = know(&views[0], &p);
        let e = everyone(&views, &p);
        let c = common(&views, &p);
        for (s, row) in rows.iter().enumerate() {
            if !row.target || (both && !p[s]) {
                continue;
            }
            targets += 1;
            bad[1] += usize::from(!k[s]);
            bad[2] += usize::from(!e[s]);
            bad[3] += usize::from(!c[s]);
            if !k[s] && p[s] && pair.is_none() {
                let t = witness(&views[0], &p, s).unwrap();
                assert_eq!(row.view[0], rows[t].view[0]);
                assert!(!p[t]);
                pair = Some((s, t));
            }
        }
    }
    assert!(targets > 0);
    println!(
        "{name:22} {:5} {targets:7} {:4} {:3} {:3} {:3}",
        rows.len(),
        bad[0],
        bad[1],
        bad[2],
        bad[3]
    );
    if let Some((s, t)) = pair {
        println!(
            "  same view {}: {}  vs  {}",
            rows[s].view[0], rows[s].trace, rows[t].trace
        );
    }
    bad
}

fn main() {
    println!("case                   states targets safe  K0   E   C (violating states)");
    check("generals", generals(false), false);
    check("generals/drop ack", generals(true), false);
    check("2PC", commit(false, false), false);
    check("2PC/forget", commit(true, false), false);
    check("2PC/premature", commit(false, true), false);
    check("election", election(false), true);
    check("election/done only", election(true), true);
}

#[test]
fn regression_counts() {
    assert_eq!(check("generals", generals(false), false), [0, 0, 0, 2]);
    assert_eq!(check("lost", generals(true), false), [0, 2, 2, 2]);
    assert_eq!(check("commit", commit(false, false), false), [0, 0, 0, 1]);
    assert_eq!(check("forget", commit(true, false), false), [0, 1, 1, 1]);
    assert_eq!(check("premature", commit(false, true), false), [3, 2, 2, 2]);
    assert_eq!(check("winner", election(false), true), [0, 0, 0, 2]);
    assert_eq!(check("blind", election(true), true), [0, 2, 2, 2]);
}
