use serde_json::{Value, json};
use stateright::history::{History, Op, Operation, Report, Verdict, check};
use stateright::semantics::register::{Register, RegisterOp, RegisterRet};
use stateright::semantics::{ConsistencyTester, LinearizabilityTester};

fn run(value: Value) -> Result<Report, String> {
    check(&serde_json::from_value(value).map_err(|e| e.to_string())?)
}

fn anomalies(operations: Value) -> Vec<&'static str> {
    let report = run(json!({"kind":"transactions","operations":operations})).unwrap();
    assert_eq!(
        report.verdict == Verdict::Verified,
        report.findings.is_empty()
    );
    let mut kinds: Vec<_> = report.findings.iter().map(|f| f.kind).collect();
    kinds.sort();
    kinds
}

#[test]
fn register_obeys_real_time_and_returns_serialization() {
    let mut data = json!({"kind":"register", "initial":0, "operations":[
        {"client":1,"op":"write","value":3,"start":1,"end":4},
        {"client":2,"op":"read","value":0,"start":3,"end":5}]});
    let r = run(data.clone()).unwrap();
    assert_eq!(r.verdict, Verdict::Verified);
    assert_eq!(r.order.unwrap(), [1, 0]);
    data["operations"][1]["start"] = json!(4);
    let r = run(data).unwrap();
    assert_eq!(r.verdict, Verdict::Violated);
    assert_eq!(r.findings[0].kind, "linearizability");
}

// All 90 interval orders for three labeled operations, each of the 64
// assignments of read(0), read(1), write(0), write(1). Directly replay
// each into Stateright's existing independent streaming tester.
#[test]
fn register_agrees_with_streaming_oracle() {
    fn permute(events: &mut [usize; 6], depth: usize, seen: &mut usize) {
        if depth < events.len() {
            for i in depth..events.len() {
                events.swap(i, depth);
                permute(events, depth + 1, seen);
                events.swap(i, depth);
            }
            return;
        }
        let when = |e| events.iter().position(|&x| x == e).unwrap() as u64;
        if (0..3).any(|i| when(2 * i) > when(2 * i + 1)) {
            return;
        }
        for bits in 0u64..64 {
            let operations = (0..3)
                .map(|i| Operation {
                    client: i as u64,
                    start: when(i * 2),
                    end: when(i * 2 + 1),
                    op: if bits & (2 << (2 * i)) == 0 {
                        Op::Read
                    } else {
                        Op::Write
                    },
                    value: (bits >> (2 * i)) & 1,
                })
                .collect::<Vec<_>>();
            let mut tester = LinearizabilityTester::new(Register(0));
            for &e in events.iter() {
                let i = e / 2;
                let op = &operations[i];
                if e % 2 == 0 {
                    let call = match op.op {
                        Op::Write => RegisterOp::Write(op.value),
                        Op::Read => RegisterOp::Read,
                    };
                    tester.on_invoke(i, call).unwrap();
                } else {
                    let ret = match op.op {
                        Op::Write => RegisterRet::WriteOk,
                        Op::Read => RegisterRet::ReadOk(op.value),
                    };
                    tester.on_return(i, ret).unwrap();
                }
            }
            let history = History::Register {
                initial: 0,
                operations,
            };
            let result = check(&history).unwrap();
            assert_eq!(
                result.verdict == Verdict::Verified,
                tester.is_consistent(),
                "{history:?}"
            );
            *seen += 1;
        }
    }
    let mut seen = 0;
    permute(&mut [0, 1, 2, 3, 4, 5], 0, &mut seen);
    assert_eq!(seen, 5760);
}

#[test]
fn session_compares_only_earlier_versions_of_same_client() {
    let mut data = json!({"kind":"session","initial":0,"operations":[
        {"client":1,"op":"read","value":1,"start":6,"end":7},
        {"client":1,"op":"write","value":2,"start":0,"end":2},
        {"client":1,"op":"read","value":3,"start":3,"end":4}
    ]});
    let r = run(data.clone()).unwrap();
    assert_eq!(r.findings[0].kind, "read-your-writes");
    assert_eq!(r.findings[0].operations, [1, 0]);
    assert_eq!(r.findings[1].kind, "monotonic-reads");
    data["operations"][0]["client"] = json!(42);
    assert_eq!(run(data).unwrap().verdict, Verdict::Verified);
}

#[test]
fn dependency_classes_overlap_but_not_every_cycle_is_g_single() {
    assert_eq!(
        anomalies(json!([
            {"writes":{"x":5,"y":2}},{"reads":{"x":5,"y":0}}
        ])),
        ["G-single", "G2-item"]
    );
    assert_eq!(
        anomalies(json!([
            {"reads":{"x":0},"writes":{"y":2}},{"reads":{"y":0},"writes":{"x":1}}
        ])),
        ["G2-item"]
    );
    assert_eq!(
        anomalies(json!([
            {"reads":{"x":0},"writes":{"x":2}},{"reads":{"x":0},"writes":{"x":1}}
        ])),
        ["G-single", "G2-item", "P4"]
    );
    assert_eq!(
        anomalies(json!([
            {"reads":{"x":1},"writes":{"y":1}},{"reads":{"y":1},"writes":{"x":1}}
        ])),
        ["G1c"]
    );
    assert_eq!(
        anomalies(json!([
            {"writes":{"x":2,"y":1}},{"writes":{"y":2,"x":1}}
        ])),
        ["G1c"]
    );
}

#[test]
fn long_fork_needs_incomparable_observers() {
    let mut ops = json!([
        {"writes":{"x":1}},{"writes":{"y":1}},{"reads":{"x":1,"y":0}},{"reads":{"x":0,"y":1}}
    ]);
    assert_eq!(anomalies(ops.clone()), ["G2-item", "Long Fork"]);
    ops[3]["reads"]["x"] = json!(1);
    assert!(anomalies(ops).is_empty());
}

#[test]
fn only_committed_transactions_enter_the_graph() {
    let mut ops = json!([
        {"writes":{"x":1},"aborted":true},{"reads":{"x":1}}
    ]);
    assert_eq!(anomalies(ops.clone()), ["G1a"]);
    ops[1]["aborted"] = json!(true);
    assert!(anomalies(ops).is_empty());
    assert!(anomalies(json!([
        {"writes":{"x":1}}, {"writes":{"x":2},"aborted":true}, {"reads":{"x":1},"writes":{"x":3}}
    ])).is_empty());
}

#[test]
fn bad_inputs_do_not_pass() {
    for ops in [
        json!([{"writes":{"x":1}},{"writes":{"x":1}}]),
        json!([{"reads":{"y":3}}]),
        json!([{"writes":{"x":0}}]),
        json!([{"reads":{"x":2},"writes":{"x":2}}]),
        json!([{"write":{"x":1}}]),
        json!([{}]),
    ] {
        assert!(run(json!({"kind":"transactions","operations":ops})).is_err());
    }
    let op = json!({"client":1,"op":"read","value":0,"start":0,"end":1});
    assert!(run(json!({"kind":"register","initial":0,"operations":[op,op]})).is_err());
}

#[test]
fn both_input_and_search_limits_are_inconclusive() {
    let mut ops: Vec<_> = (0..64)
        .map(|client| Operation {
            client,
            start: 0,
            end: 1,
            op: Op::Write,
            value: 1,
        })
        .collect();
    let verdict = |operations| {
        check(&History::Register {
            initial: 0,
            operations,
        })
        .unwrap()
        .verdict
    };
    assert_eq!(verdict(ops.clone()), Verdict::Verified);
    ops.push(Operation {
        client: 65,
        start: 0,
        end: 1,
        op: Op::Read,
        value: 2,
    });
    assert_eq!(verdict(ops.clone()), Verdict::Inconclusive);
    assert_eq!(verdict(ops.split_off(47)), Verdict::Inconclusive);
}

#[test]
fn reject_duplicate_items_before_overwriting_evidence() {
    let raw = r#"{"kind":"transactions","operations":[{"reads":{"x":5,"x":0}}]}"#;
    assert!(serde_json::from_str::<History>(raw).is_err());
}

// Six directed pairs, each with no edge, wr, rw or both. Encode each
// edge on a fresh key. The independent oracle enumerates simple cycles
// and their possible edge labels directly, without computing reachability.
#[test]
fn all_three_vertex_dependency_graphs() {
    use stateright::history::Transaction;
    for graph in 0..4096 {
        let mut bits = graph;
        let mut labels = [[0; 3]; 3];
        let mut operations = vec![Transaction::default(); 3];
        for i in 0..3 {
            operations[i].writes.insert(format!("own{i}"), 1);
            for j in 0..3 {
                if i == j {
                    continue;
                }
                let mask = bits & 3;
                bits >>= 2;
                labels[i][j] = mask;
                if mask & 1 != 0 {
                    operations[i].writes.insert(format!("wr{i}{j}"), 1);
                    operations[j].reads.insert(format!("wr{i}{j}"), 1);
                }
                if mask & 2 != 0 {
                    operations[i].reads.insert(format!("rw{i}{j}"), 0);
                    operations[j].writes.insert(format!("rw{i}{j}"), 1);
                }
            }
        }
        let mut counts = [false; 4];
        for cycle in [&[0, 1][..], &[1, 2], &[2, 0], &[0, 1, 2], &[0, 2, 1]] {
            for assignment in 0u32..(1 << cycle.len()) {
                if cycle.iter().enumerate().all(|(i, &from)| {
                    let to = cycle[(i + 1) % cycle.len()];
                    labels[from][to] & (1 << ((assignment >> i) & 1)) != 0
                }) {
                    counts[assignment.count_ones() as usize] = true;
                }
            }
        }
        let r = check(&History::Transactions { operations }).unwrap();
        let found = |kind| r.findings.iter().any(|f| f.kind == kind);
        assert_eq!(found("G1c"), counts[0], "graph {graph}");
        assert_eq!(found("G-single"), counts[1], "graph {graph}");
        assert_eq!(
            found("G2-item"),
            counts[1..].contains(&true),
            "graph {graph}"
        );
    }
}
