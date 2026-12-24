//! Independent local checks on forward edges. No reverse graph, search or
//! predecessor counters are used here. Input and evidence are separate so
//! callers can supply a trusted problem when checking an untrusted certificate.
use super::ctl::{Expr, Paths};
use super::{Ctl, Graph, Model, Reason};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt::Write;

/// Labels and discovery ranks for one distinct subformula in DAG postorder.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CtlEvidence {
    pub labels: Vec<bool>,
    /// Empty for pointwise and next operators. For globally this is the
    /// ranking of the complementary until problem. Zero denotes a goal or
    /// a state outside the least fixed point.
    pub ranks: Vec<usize>,
}

/// Serializable evidence for CTL on a completed graph without fairness.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CtlCertificate {
    pub rows: Vec<CtlEvidence>,
}

/// Serializable input tables for independent checking. The last node is
/// the root formula. Child indices refer to strictly earlier nodes. The
/// graph contains completed transitions, including any implicit idle edges.
/// Atom names play no role. Compare against a freshly exported problem to
/// bind a third-party result to your own graph, predicates and query.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CtlProblem {
    edges: Vec<Vec<usize>>,
    roots: Vec<usize>,
    nodes: Vec<Node>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum Node {
    Atom(Vec<bool>),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    // The flag is true for universal quantification.
    Next(bool, usize),
    Until(bool, usize, usize),
    Globally(bool, usize),
}

impl<M: Model> Graph<'_, M> {
    /// Re-evaluates each atomic predicate once per state. This is independent
    /// of certificate generation. Use pure, total predicates.
    pub fn ctl_problem(&self, formula: &Ctl<M::State>) -> Result<CtlProblem, Reason> {
        use Expr::*;
        let mut edges = Vec::with_capacity(self.out.len());
        for row in &self.out {
            self.limits.poll()?;
            edges.push(row.iter().map(|e| e.to).collect());
        }
        let mut nodes = Vec::new();
        let mut ids = HashMap::new();
        let mut stack = vec![formula];
        while let Some(&f) = stack.last() {
            self.limits.poll()?;
            let id = |x: &Ctl<_>| ids.get(&x.id()).copied();
            let children = match &*f.0 {
                State(..) | Constant(_) => [None, None],
                Not(a) | Next(_, a) | Globally(_, a) => [Some(a), None],
                And(a, b) | Or(a, b) | Until(_, a, b) => [Some(a), Some(b)],
            };
            if let Some(child) = children.into_iter().flatten().find(|x| id(x).is_none()) {
                stack.push(child);
                continue;
            }
            let idx = |x: &Ctl<_>| ids[&x.id()];
            let node = match &*f.0 {
                Constant(v) => Node::Atom(vec![*v; self.states.len()]),
                State(_, test) => {
                    let mut table = Vec::with_capacity(self.states.len());
                    for s in &self.states {
                        self.limits.poll()?;
                        table.push(test(s));
                    }
                    Node::Atom(table)
                }
                Not(a) => Node::Not(idx(a)),
                And(a, b) => Node::And(idx(a), idx(b)),
                Or(a, b) => Node::Or(idx(a), idx(b)),
                Next(p, a) => Node::Next(matches!(p, Paths::All), idx(a)),
                Until(p, a, b) => Node::Until(matches!(p, Paths::All), idx(a), idx(b)),
                Globally(p, a) => Node::Globally(matches!(p, Paths::All), idx(a)),
            };
            ids.insert(f.id(), nodes.len());
            nodes.push(node);
            stack.pop();
        }
        self.limits.poll()?;
        Ok(CtlProblem {
            edges,
            roots: self.roots.clone(),
            nodes,
        })
    }
}

fn pre(row: &[usize], all: bool, test: impl Fn(usize) -> bool) -> bool {
    if all {
        row.iter().copied().all(test)
    } else {
        row.iter().copied().any(test)
    }
}

impl Node {
    fn well_formed(&self, i: usize, n: usize) -> bool {
        match *self {
            Self::Atom(ref a) => a.len() == n,
            Self::Not(a) | Self::Next(_, a) | Self::Globally(_, a) => a < i,
            Self::And(a, b) | Self::Or(a, b) | Self::Until(_, a, b) => a < i && b < i,
        }
    }

    fn check(&self, s: usize, row: &[usize], prev: &[CtlEvidence], ev: &CtlEvidence) -> bool {
        let value = ev.labels[s];
        let label = |i: usize| prev[i].labels[s];
        let (all, guard, goal, dual) = match *self {
            Self::Atom(ref a) => return value == a[s],
            Self::Not(a) => return value != label(a),
            Self::And(a, b) => return value == (label(a) && label(b)),
            Self::Or(a, b) => return value == (label(a) || label(b)),
            Self::Next(all, a) => return value == pre(row, all, |t| prev[a].labels[t]),
            Self::Until(all, a, b) => (all, label(a), label(b), false),
            Self::Globally(all, a) => (!all, true, !label(a), true),
        };
        let member = |t: usize| ev.labels[t] != dual;
        let rank = ev.ranks[s];
        if goal {
            member(s) && rank == 0
        } else if member(s) {
            // Strict descent excludes circular justifications for membership.
            guard && pre(row, all, |t| member(t) && ev.ranks[t] < rank)
        } else {
            // Closure in the other direction prevents omitting reachable goals.
            rank == 0 && !(guard && pre(row, all, member))
        }
    }
}

impl CtlProblem {
    /// Check all subformula labels and ranks, returning the validated root
    /// labels in state order. An error means the input or evidence is invalid.
    /// Both satisfied and violated queries can have valid certificates.
    pub fn validate<'a>(&self, cert: &'a CtlCertificate) -> Result<&'a [bool], Reason> {
        let n = self.edges.len();
        if self.roots.is_empty()
            || self.roots.iter().any(|&s| s >= n)
            || self
                .edges
                .iter()
                .any(|r| r.is_empty() || r.iter().any(|&t| t >= n))
        {
            return Err(Reason::Invalid("invalid completed CTL graph".into()));
        }
        if self.nodes.is_empty() || self.nodes.len() != cert.rows.len() {
            return Err(Reason::Invalid("invalid CTL row count".into()));
        }
        for (i, node) in self.nodes.iter().enumerate() {
            let ev = &cert.rows[i];
            let ranked = matches!(node, Node::Until(..) | Node::Globally(..));
            if !node.well_formed(i, n)
                || ev.labels.len() != n
                || ev.ranks.len() != if ranked { n } else { 0 }
                || ev.ranks.iter().any(|&r| r >= n)
            {
                return Err(Reason::Invalid(format!("malformed CTL row {i}")));
            }
            for (s, row) in self.edges.iter().enumerate() {
                if !node.check(s, row, &cert.rows[..i], ev) {
                    let why = format!("invalid CTL row {i} at state {s}");
                    return Err(Reason::Invalid(why));
                }
            }
        }
        Ok(&cert.rows[self.nodes.len() - 1].labels)
    }

    /// Return whether every initial state satisfies the formula after validation.
    pub fn satisfies(&self, cert: &CtlCertificate) -> Result<bool, Reason> {
        let labels = self.validate(cert)?;
        Ok(self.roots.iter().all(|&s| labels[s]))
    }
}

impl CtlProblem {
    /// Generate a standalone Lean module importing `verification/BranchCTL.lean`.
    /// It checks ranks and recomputes root labels using bounded fixed-point
    /// iteration. Intended for small instances. Proofs concern the printed
    /// tables, so compare those tables to the intended inputs independently.
    /// No predicate names or other user strings enter the generated program.
    pub fn lean_source(&self, cert: &CtlCertificate) -> Result<String, Reason> {
        let holds = self.satisfies(cert)?;
        let n = self.edges.len();
        let mut out = String::from("import BranchCTL\nopen BranchCTL\nnamespace CTLInstance\n");
        writeln!(out, "def g : Graph {n} := fun s =>").unwrap();
        let edges = &self.edges;
        writeln!(out, "  ({edges:?} : List (List (Fin {n}))).getD s.val []").unwrap();
        writeln!(out, "def roots : List (Fin {n}) := {:?}", self.roots).unwrap();
        for (i, node) in self.nodes.iter().enumerate() {
            let ev = &cert.rows[i];
            let body = match *node {
                Node::Atom(ref a) => {
                    format!(".atom (fun s => ({a:?} : List Bool).getD s.val false)")
                }
                Node::Not(a) => format!(".neg f{a}"),
                Node::And(a, b) => format!(".conj f{a} f{b}"),
                Node::Or(a, b) => format!(".disj f{a} f{b}"),
                Node::Next(all, a) => format!(".next {all} f{a}"),
                Node::Until(all, a, b) => format!(".until {all} f{a} f{b}"),
                Node::Globally(all, a) => format!(".globally {all} f{a}"),
            };
            writeln!(out, "def f{i} : Formula {n} := {body}").unwrap();
            let labels = &ev.labels;
            writeln!(out, "def x{i} : Label {n} := fun s =>").unwrap();
            writeln!(out, "  ({labels:?} : List Bool).getD s.val false").unwrap();
            let claim = format!("x{i} s = true ↔ Holds g f{i} s");
            writeln!(out, "theorem row{i} (s : Fin {n}) : {claim} :=").unwrap();
            writeln!(out, "  checkLabels_sound g f{i} x{i} (by decide) s").unwrap();
            let args = match *node {
                Node::Until(all, a, b) => format!("{all} x{a} x{b} x{i}"),
                Node::Globally(all, a) => {
                    let dual = !all;
                    let goal = format!("(fun s => !(x{a} s))");
                    format!("{dual} (fun _ => true) {goal} (fun s => !(x{i} s))")
                }
                _ => continue,
            };
            let ranks = &ev.ranks;
            writeln!(out, "def r{i} : Fin {n} → Nat := fun s =>").unwrap();
            writeln!(out, "  ({ranks:?} : List Nat).getD s.val 0").unwrap();
            writeln!(
                out,
                "example : checkUntil g {args} r{i} = true := by decide"
            )
            .unwrap();
        }
        let k = self.nodes.len() - 1;
        let claim = format!("∀ s ∈ roots, Holds g f{k} s");
        let verdict = if holds { "verified" } else { "violated" };
        let sign = if holds { "" } else { "¬ " };
        writeln!(out, "theorem {verdict} : {sign}({claim}) := by").unwrap();
        writeln!(out, "  simp only [← row{k}, ← List.all_eq_true]").unwrap();
        writeln!(out, "  decide").unwrap();
        writeln!(out, "end CTLInstance").unwrap();
        Ok(out)
    }
}
