//! Check one bounded execution history at a time.
//!
//! The caller supplies the operations (including their intervals or version
//! order). A successful result applies only to that history. See
//! `docs/history.md` for the JSON format and the precise anomaly definitions.
//!
//! ```
//! use stateright::history::{check, History, Verdict};
//! let h: History = serde_json::from_str(r#"{
//!   "kind":"register", "initial":0, "operations":[
//!     {"client":1,"start":0,"end":2,"op":"write","value":7},
//!     {"client":2,"start":2,"end":3,"op":"read","value":0}
//!   ]
//! }"#).unwrap();
//! assert_eq!(check(&h).unwrap().verdict, Verdict::Violated);
//! ```

use crate::semantics::SequentialSpec;
use crate::semantics::register::{Register, RegisterOp, RegisterRet};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};

mod transactions;

/// An input history. Times, versions, clients and values are unsigned integers.
#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum History {
    /// One multi-writer register with arbitrary values.
    Register {
        /// Initial contents.
        initial: u64,
        /// Completed operations in any order.
        operations: Vec<Operation>,
    },
    /// Session monotonicity for one versioned object.
    Session {
        /// Lowest possible version.
        initial: u64,
        /// Completed operations with version numbers for values.
        operations: Vec<Operation>,
    },
    /// Committed and aborted transactions on versioned items.
    Transactions {
        /// All transactions including writers of every observed nonzero version.
        operations: Vec<Transaction>,
    },
}

/// A single completed operation, with a half-open time interval.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Operation {
    /// ID of one sequential session.
    pub client: u64,
    /// Invocation time.
    pub start: u64,
    /// Response time, strictly after invocation.
    pub end: u64,
    /// Operation type.
    pub op: Op,
    /// Value written or returned by a read.
    pub value: u64,
}

/// Access to a register.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Op {
    /// Observe the value.
    Read,
    /// Replace the value.
    Write,
}

/// Item reads followed by writes. Each key has its own total version order.
/// The initial version is zero. Writes must use unique nonzero versions per key.
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Transaction {
    /// Version seen per key before performing any writes.
    #[serde(default, deserialize_with = "transactions::items")]
    pub reads: BTreeMap<String, u64>,
    /// Final version written per key.
    #[serde(default, deserialize_with = "transactions::items")]
    pub writes: BTreeMap<String, u64>,
    /// Aborted writers can be the source of G1a but do not enter the committed graph.
    #[serde(default)]
    pub aborted: bool,
}

/// Result of evaluating the selected checks.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub enum Verdict {
    /// No checked anomaly in this history.
    Verified,
    /// At least one checked anomaly.
    Violated,
    /// Search or input bound exceeded.
    Inconclusive,
}

/// A witness to one anomaly. Operation numbers index the original input.
#[derive(Debug, Serialize)]
pub struct Finding {
    /// Anomaly name, e.g. `G-single`.
    pub kind: &'static str,
    /// Implicated operations. For a cycle the last operation links back to the first.
    pub operations: Vec<usize>,
}

/// Bounded history check, with at most one witness for each anomaly class.
#[derive(Debug, Serialize)]
pub struct Report {
    /// Aggregate verdict for this specific input.
    pub verdict: Verdict,
    /// Empty unless violated.
    pub findings: Vec<Finding>,
    /// A valid serialization of a successful register history.
    pub order: Option<Vec<usize>>,
    /// Explanation for an inconclusive verdict.
    pub reason: Option<String>,
}

impl Report {
    fn clean() -> Self {
        Self {
            verdict: Verdict::Verified,
            findings: Vec::new(),
            order: None,
            reason: None,
        }
    }
    fn limit(reason: &str) -> Self {
        Self {
            verdict: Verdict::Inconclusive,
            reason: Some(reason.into()),
            ..Self::clean()
        }
    }
    fn record(&mut self, kind: &'static str, operations: impl Into<Vec<usize>>) {
        if !self.findings.iter().any(|f| f.kind == kind) {
            self.verdict = Verdict::Violated;
            self.findings.push(Finding {
                kind,
                operations: operations.into(),
            });
        }
    }
}

/// Check up to 64 operations. Reject malformed histories separately from
/// contract failures. Resource exhaustion yields an inconclusive verdict.
pub fn check(history: &History) -> Result<Report, String> {
    let ops = match history {
        History::Transactions { operations } => {
            if operations.len() > 64
                || operations
                    .iter()
                    .any(|t| t.reads.len() + t.writes.len() > 64)
            {
                return Ok(Report::limit(
                    "at most 64 transactions and 64 accesses per transaction",
                ));
            }
            return transactions::check(operations);
        }
        History::Register { operations, .. } | History::Session { operations, .. } => operations,
    };
    if ops.len() > 64 {
        return Ok(Report::limit("at most 64 operations"));
    }
    for (i, op) in ops.iter().enumerate() {
        if op.start >= op.end {
            return Err(format!("invalid interval at {i}"));
        }
        if ops[..i]
            .iter()
            .any(|other| op.client == other.client && op.start < other.end && other.start < op.end)
        {
            return Err(format!("overlapping operations of client {}", op.client));
        }
    }
    match history {
        History::Session { initial, .. } => session(*initial, ops),
        History::Register { initial, .. } => Ok(register(*initial, ops)),
        History::Transactions { .. } => unreachable!(),
    }
}

fn session(initial: u64, ops: &[Operation]) -> Result<Report, String> {
    let mut report = Report::clean();
    let mut writes = HashSet::new();
    for (i, op) in ops.iter().enumerate() {
        if op.value < initial {
            return Err(format!("version below initial at {i}"));
        }
        if matches!(op.op, Op::Write) {
            if op.value == initial || !writes.insert(op.value) {
                return Err(format!("duplicate version at {i}"));
            }
            continue;
        }
        for (j, prev) in ops.iter().enumerate() {
            if prev.client == op.client && prev.end <= op.start && prev.value > op.value {
                let kind = match prev.op {
                    Op::Read => "monotonic-reads",
                    Op::Write => "read-your-writes",
                };
                report.record(kind, [j, i]);
            }
        }
    }
    Ok(report)
}

// Topological search of the real-time precedence relation. Two prefixes
// with the same completed set and register have identical valid suffixes.
fn register(initial: u64, ops: &[Operation]) -> Report {
    struct Search<'a> {
        ops: &'a [Operation],
        before: Vec<u64>,
        seen: HashSet<(u64, u64)>,
        order: Vec<usize>,
    }
    impl Search<'_> {
        fn visit(&mut self, done: u64, value: u64) -> Option<bool> {
            if self.order.len() == self.ops.len() {
                return Some(true);
            }
            if !self.seen.insert((done, value)) {
                return Some(false);
            }
            if self.seen.len() > 100_000 {
                return None;
            }
            for (i, op) in self.ops.iter().enumerate() {
                let bit = 1u64 << i;
                if done & bit != 0 || self.before[i] & !done != 0 {
                    continue;
                }
                let mut reg = Register(value);
                let (call, ret) = match op.op {
                    Op::Write => (RegisterOp::Write(op.value), RegisterRet::WriteOk),
                    Op::Read => (RegisterOp::Read, RegisterRet::ReadOk(op.value)),
                };
                if reg.is_valid_step(&call, &ret) {
                    self.order.push(i);
                    if self.visit(done | bit, reg.0)? {
                        return Some(true);
                    }
                    self.order.pop();
                }
            }
            Some(false)
        }
    }
    let before = ops
        .iter()
        .map(|op| {
            ops.iter()
                .enumerate()
                .filter(|(_, prev)| prev.end <= op.start)
                .fold(0, |bits, (i, _)| bits | (1u64 << i))
        })
        .collect();
    let mut search = Search {
        ops,
        before,
        seen: HashSet::new(),
        order: Vec::new(),
    };
    let mut report = Report::clean();
    match search.visit(0, initial) {
        Some(true) => report.order = Some(search.order),
        Some(false) => report.record("linearizability", (0..ops.len()).collect::<Vec<_>>()),
        None => return Report::limit("register search exceeded 100000 configurations"),
    }
    report
}
