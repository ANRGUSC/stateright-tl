//! Lasso, a model checker verified in Lean, as a second engine for the LTL queries of [`Graph::check`].
//!
//! A [`Session`] hands the explored graph and the values of its predicates to a local worker process, which
//! decides each query with Lasso alone. Rust turns the answer into a [`Verdict`] and validates every
//! counterexample before returning it. `integration/lasso-worker/PROTOCOL.md` specifies the representation.
use super::*;
use serde::Serializer;
use std::{
    fmt,
    path::PathBuf,
    str::FromStr,
    time::{Duration, Instant},
};

mod bundle;
mod query;
mod worker;
use query::{Columns, Lowered};
use worker::{Ids, Worker};

/// The revision of [Lasso](https://github.com/verse-lab/Lasso) that the worker must contain.
pub const LASSO_REVISION: &str = "221eed6f68db435a6336282cb78134ffa5bc0e6b";

/// Which engine decides an LTL query.
///
#[doc = include_str!("../../docs/temporal/lasso.md")]
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Backend {
    /// The Rust checker, as [`Graph::check`].
    #[default]
    Rust,
    /// Lasso alone. Rust supplies the graph and validates counterexamples. It never decides the query.
    Lasso,
    /// Both. A conclusive verdict requires that they agree.
    Both,
}
impl fmt::Display for Backend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Rust => "rust",
            Self::Lasso => "lasso",
            Self::Both => "both",
        })
    }
}
impl FromStr for Backend {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        [Self::Rust, Self::Lasso, Self::Both]
            .into_iter()
            .find(|b| b.to_string() == s)
            .ok_or_else(|| format!("unknown backend {s:?}, expected rust, lasso or both"))
    }
}

/// How to find and run the Lasso worker. The default suits an installation made by `integration/lasso-worker/setup.sh`.
#[derive(Clone, Debug, Default)]
pub struct LassoOptions {
    executable: Option<PathBuf>,
    timeout: Option<Duration>,
    bundles: Option<PathBuf>,
}
impl LassoOptions {
    /// Run this worker. Otherwise the `STATERIGHT_LASSO` variable names it, and otherwise it is the
    /// installation of this version in the user's data directory. The first of these that is set must work.
    pub fn executable(mut self, path: impl Into<PathBuf>) -> Self {
        self.executable = Some(path.into());
        self
    }
    /// Stop Lasso after this long on one query, besides any [`Limits::deadline`] of the graph.
    pub fn timeout(mut self, limit: Duration) -> Self {
        self.timeout = Some(limit);
        self
    }
    /// Save a reproducible record below this directory when the engines disagree or a counterexample of Lasso
    /// fails validation. A record holds the graph, predicate values and names, but no states or actions.
    pub fn bundles(mut self, directory: impl Into<PathBuf>) -> Self {
        self.bundles = Some(directory.into());
        self
    }
}

/// Why Lasso gave no verdict. None of these is ever reported as a verified property.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[non_exhaustive]
pub enum LassoFailure {
    /// No worker is installed where one was expected.
    Missing(String),
    /// The worker could not be started.
    Start(String),
    /// The worker was built from other sources or speaks another protocol.
    Incompatible(String),
    /// The worker exited or closed its output.
    Exited(String),
    /// The worker rejected a request.
    Rejected(String),
    /// The worker sent something other than the answer to the query.
    Protocol(String),
    /// The counterexample did not pass validation in Rust.
    InvalidTrace(String),
    /// A predicate gave different answers for the same step.
    Impure(String),
    /// This backend cannot run the query as asked.
    Unsupported(String),
    /// A deadline or timeout passed, or the search was cancelled.
    Interrupted(Reason),
}
impl fmt::Display for LassoFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use LassoFailure::*;
        match self {
            Missing(m) => write!(f, "no Lasso worker: {m}"),
            Start(m) => write!(f, "the Lasso worker did not start: {m}"),
            Incompatible(m) => write!(f, "incompatible Lasso worker: {m}"),
            Exited(m) => write!(f, "the Lasso worker stopped: {m}"),
            Rejected(m) => write!(f, "the Lasso worker rejected the request: {m}"),
            Protocol(m) => write!(f, "invalid answer from the Lasso worker: {m}"),
            InvalidTrace(m) => write!(f, "invalid counterexample from Lasso: {m}"),
            Impure(m) => write!(f, "predicate {m:?} is not a function of its arguments"),
            Unsupported(m) => write!(f, "not supported by the Lasso backend: {m}"),
            Interrupted(r) => write!(f, "interrupted: {r:?}"),
        }
    }
}
impl std::error::Error for LassoFailure {}
impl LassoFailure {
    fn reason(&self) -> Reason {
        match self {
            Self::Interrupted(r) => r.clone(),
            Self::Unsupported(m) => Reason::Unsupported(m.clone()),
            other => Reason::Internal(other.to_string()),
        }
    }
}

/// Where the time of one check went. A phase that did not run is zero.
#[derive(Clone, Copy, Debug, Default, Serialize)]
#[non_exhaustive]
pub struct Times {
    /// Starting the worker and agreeing on versions.
    #[serde(rename = "startup_ms", serialize_with = "ms")]
    pub startup: Duration,
    /// Evaluating predicates on the graph.
    #[serde(rename = "evaluate_ms", serialize_with = "ms")]
    pub evaluate: Duration,
    /// Encoding requests.
    #[serde(rename = "encode_ms", serialize_with = "ms")]
    pub encode: Duration,
    /// Waiting for the worker, except for the phases it reports itself.
    #[serde(rename = "transport_ms", serialize_with = "ms")]
    pub transport: Duration,
    /// Decoding and indexing the graph in the worker.
    #[serde(rename = "load_ms", serialize_with = "ms")]
    pub load: Duration,
    /// Decoding the query in the worker.
    #[serde(rename = "parse_ms", serialize_with = "ms")]
    pub parse: Duration,
    /// Deciding the query, including the feasibility of the fairness assumptions.
    #[serde(rename = "check_ms", serialize_with = "ms")]
    pub check: Duration,
    /// Validating the counterexample in Rust.
    #[serde(rename = "validate_ms", serialize_with = "ms")]
    pub validate: Duration,
    #[serde(rename = "total_ms", serialize_with = "ms")]
    pub total: Duration,
}
fn ms<S: Serializer>(d: &Duration, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_f64(d.as_secs_f64() * 1e3)
}

/// What the worker says about itself.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[non_exhaustive]
pub struct WorkerInfo {
    pub executable: PathBuf,
    pub protocol: u32,
    pub lasso: String,
    pub lean: String,
    /// Identifies the worker sources. It equals the digest compiled into this crate.
    pub sources: String,
    pub target: String,
}

/// The outcome of one engine.
#[derive(Clone, Debug, Serialize)]
#[non_exhaustive]
pub struct EngineReport {
    /// A violation here has passed every check of [`Session::check`].
    pub verdict: Verdict,
    /// Why Lasso gave no verdict. The verdict is then inconclusive.
    pub failure: Option<LassoFailure>,
    /// A run Lasso found that satisfies the fairness assumptions, if it had to look for one.
    pub fair_run: Option<Trace>,
    /// Whether the counterexample was also replayed on the model. See [`Session::replaying`].
    pub replayed: bool,
    pub times: Times,
    pub worker: Option<WorkerInfo>,
    /// Peak resident memory of the worker so far in KiB, on Linux.
    pub worker_peak_kib: Option<u64>,
}
impl EngineReport {
    fn new(verdict: Verdict) -> Self {
        Self {
            verdict,
            failure: None,
            fair_run: None,
            replayed: false,
            times: Times::default(),
            worker: None,
            worker_peak_kib: None,
        }
    }
}

/// How two engines compare.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[non_exhaustive]
pub enum Consensus {
    /// Both verified the property, both violated it, or both found no fair behavior.
    Agree,
    /// Both concluded, differently. At least one of them, or the bridge between them, is wrong.
    Disagree,
    /// At least one gave no conclusion.
    Incomplete,
}

/// The result of a query under a chosen [`Backend`].
#[derive(Clone, Debug, Serialize)]
#[non_exhaustive]
pub struct BackendReport {
    pub backend: Backend,
    /// The verdict of the engine that ran. For [`Backend::Both`] it is conclusive only if the engines agree.
    pub verdict: Verdict,
    /// Only for [`Backend::Both`].
    pub consensus: Option<Consensus>,
    pub rust: Option<EngineReport>,
    pub lasso: Option<EngineReport>,
    /// The record saved for this query. See [`LassoOptions::bundles`].
    pub bundle: Option<PathBuf>,
    /// Why a requested record could not be saved.
    pub bundle_error: Option<String>,
}
impl BackendReport {
    pub fn is_verified(&self) -> bool {
        self.verdict == Verdict::Verified
    }
    /// The validated counterexample of a violation.
    pub fn trace(&self) -> Option<&Trace> {
        match &self.verdict {
            Verdict::Violated(t) => Some(t),
            _ => None,
        }
    }
}
fn brief(v: &Verdict) -> String {
    match v {
        Verdict::Violated(t) => format!(
            "Violated, {} steps then a cycle of {}",
            t.prefix.len(),
            t.cycle.len()
        ),
        other => format!("{other:?}"),
    }
}
impl fmt::Display for BackendReport {
    /// One line for the verdict and one for each engine.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.verdict {
            Verdict::Inconclusive(Reason::NoFairBehavior) => f.write_str("No fair behavior")?,
            Verdict::Inconclusive(_) => f.write_str("Inconclusive")?,
            conclusion => f.write_str(&brief(conclusion))?,
        }
        if self.consensus == Some(Consensus::Disagree) {
            f.write_str(", the engines disagree")?;
        }
        for (name, engine) in [("rust", &self.rust), ("lasso", &self.lasso)] {
            let Some(e) = engine else { continue };
            let total = e.times.total.as_secs_f64() * 1e3;
            match &e.failure {
                Some(failure) => write!(f, "\n  {name:<5} {failure} ({total:.3} ms)")?,
                None => write!(f, "\n  {name:<5} {} ({total:.3} ms)", brief(&e.verdict))?,
            }
        }
        if let Some(path) = &self.bundle {
            write!(f, "\n  record {}", path.display())?;
        }
        Ok(())
    }
}

/// The rules for [`Backend::Both`]. Nothing but matching conclusions yields a conclusion.
fn combine(rust: &EngineReport, lasso: &EngineReport) -> (Verdict, Consensus) {
    use Verdict::*;
    let none = Inconclusive(Reason::NoFairBehavior);
    let incomplete = |v: &Verdict| !matches!(v, Verified | Violated(_)) && *v != none;
    match (&rust.verdict, &lasso.verdict) {
        (Verified, Verified) => (Verified, Consensus::Agree),
        (Violated(t), Violated(_)) => (Violated(t.clone()), Consensus::Agree),
        (a, b) if *a == none && *b == none => (none, Consensus::Agree),
        (a, b) if incomplete(a) || incomplete(b) => {
            // Name the cause. Prefer the engine that would have been used by default.
            let (name, v) = if incomplete(a) {
                ("Rust", a)
            } else {
                ("Lasso", b)
            };
            let reason = match v {
                Inconclusive(r) => r.clone(),
                other => Reason::Internal(format!("unexpected verdict {other:?} from {name}")),
            };
            (Inconclusive(reason), Consensus::Incomplete)
        }
        (a, b) => {
            let message = format!(
                "the engines disagree. Rust: {}. Lasso: {}",
                brief(a),
                brief(b)
            );
            (Inconclusive(Reason::Internal(message)), Consensus::Disagree)
        }
    }
}

/// Does any run satisfy the fairness assumptions? Lasso decides this once per session.
enum Feasible {
    Unknown,
    Yes(Option<Trace>),
    No,
}

type Replay<'m, M> = fn(&Graph<'m, M>, &Trace) -> bool;

/// Several LTL queries on one graph under the same fairness assumptions, by one or both engines.
///
/// The first query for Lasso starts a worker and sends it the graph. Later ones send only predicates the
/// session has not seen. Clones of a [`Formula`] share their predicates, so build an atom once and clone it.
/// Dropping the session ends the worker. A failed worker is discarded and the next query starts another.
///
/// Predicates must be functions of their arguments. A session evaluates each once per state or step for Lasso and
/// reuses the values. Only along counterexamples are they evaluated again.
pub struct Session<'g, 'm, M: Model> {
    rust: Assuming<'g, 'm, M>,
    backend: Backend,
    options: LassoOptions,
    replay: Option<Replay<'m, M>>,
    columns: Columns<M::State, M::Action>,
    feasible: Feasible,
    worker: Option<Worker>,
    graph: u64,
    queries: u64,
}
impl<'g, 'm, M: Model> Assuming<'g, 'm, M> {
    /// Check formulas with another engine, keeping its worker between them.
    pub fn with_backend(self, backend: Backend, options: LassoOptions) -> Session<'g, 'm, M> {
        Session {
            rust: self,
            backend,
            options,
            replay: None,
            columns: Columns::default(),
            feasible: Feasible::Unknown,
            worker: None,
            graph: rand::random(),
            queries: 0,
        }
    }
}
impl<'m, M: Model> Graph<'m, M> {
    /// [`Graph::check`] by a chosen engine, with default [`LassoOptions`]. For Lasso this starts a worker and
    /// sends it the graph. Use [`Assuming::with_backend`] to check several formulas or set options.
    pub fn check_with_backend(
        &self,
        p: &Formula<M::State, M::Action>,
        fs: &[Fairness<M::State, M::Action>],
        backend: Backend,
    ) -> BackendReport {
        self.assuming(fs)
            .with_backend(backend, LassoOptions::default())
            .check(p)
    }
}
impl<'m, M: Model> Session<'_, 'm, M>
where
    M::State: Eq,
    M::Action: Clone + PartialEq,
{
    /// Also require that every counterexample passes [`Graph::replay`] on the model itself.
    pub fn replaying(mut self) -> Self {
        self.replay = Some(Graph::replay);
        self
    }
}
impl<'m, M: Model> Session<'_, 'm, M> {
    /// Check with the engine this session was made for.
    ///
    /// A violation by Lasso is returned only if its trace starts in an initial state, follows existing slots, closes a
    /// nonempty cycle, satisfies every fairness assumption and refutes the formula, all by [`Graph::fair`] and
    /// [`Graph::holds`], which share no code with either engine's search. The Rust engine does the same itself.
    pub fn check(&mut self, p: &Formula<M::State, M::Action>) -> BackendReport {
        self.check_with(p, self.backend)
    }
    /// Check with another engine this time. The worker stays available.
    pub fn check_with(
        &mut self,
        p: &Formula<M::State, M::Action>,
        backend: Backend,
    ) -> BackendReport {
        let rust = (backend != Backend::Lasso).then(|| self.check_rust(p));
        let lasso = (backend != Backend::Rust).then(|| self.check_lasso(p));
        let (verdict, consensus) = match (&rust, &lasso) {
            (Some(a), Some(b)) => {
                let (verdict, consensus) = combine(a, b);
                (verdict, Some(consensus))
            }
            (Some(one), None) | (None, Some(one)) => (one.verdict.clone(), None),
            (None, None) => unreachable!(),
        };
        let mut report = BackendReport {
            backend,
            verdict,
            consensus,
            rust,
            lasso,
            bundle: None,
            bundle_error: None,
        };
        if let (Some(directory), Some(lasso)) = (&self.options.bundles, &report.lasso) {
            if consensus == Some(Consensus::Disagree)
                || matches!(lasso.failure, Some(LassoFailure::InvalidTrace(_)))
            {
                match self.save(directory, p, &report) {
                    Ok(path) => report.bundle = Some(path),
                    Err(e) => report.bundle_error = Some(e.to_string()),
                }
            }
        }
        report
    }
    /// Start the worker and send it the graph now, rather than at the first query.
    pub fn warm_up(&mut self) -> Result<WorkerInfo, LassoFailure> {
        let until = self.deadline();
        self.supported()?;
        self.connect(&mut Times::default(), until)?;
        Ok(self.worker.as_ref().unwrap().info.clone())
    }

    fn check_rust(&mut self, p: &Formula<M::State, M::Action>) -> EngineReport {
        let start = Instant::now();
        let mut report = EngineReport::new(self.rust.check(p));
        report.times.check = start.elapsed();
        // `Graph::check` has already put its trace through `fair` and `holds`.
        if let (Verdict::Violated(t), Some(replay)) = (&report.verdict, self.replay) {
            let checked = Instant::now();
            report.replayed = replay(self.rust.graph, t);
            report.times.validate = checked.elapsed();
            if !report.replayed {
                let m = "the model does not replay the counterexample from Rust";
                report.verdict = Verdict::Inconclusive(Reason::Internal(m.into()));
            }
        }
        report.times.total = start.elapsed();
        report
    }

    fn check_lasso(&mut self, p: &Formula<M::State, M::Action>) -> EngineReport {
        let start = Instant::now();
        let mut report = EngineReport::new(Verdict::Verified);
        let until = self.deadline();
        // Nothing but an answer from the worker leads to a conclusion.
        report.verdict = match self.decide(p, until, &mut report) {
            Ok(verdict) => {
                report.replayed = matches!(verdict, Verdict::Violated(_)) && self.replay.is_some();
                verdict
            }
            Err(failure) => {
                let verdict = Verdict::Inconclusive(failure.reason());
                if !matches!(failure, LassoFailure::Unsupported(_)) {
                    self.worker = None;
                }
                report.failure = Some(failure);
                verdict
            }
        };
        if let Some(worker) = &self.worker {
            report.worker_peak_kib = worker.peak_kib();
        }
        report.times.total = start.elapsed();
        report
    }
    fn decide(
        &mut self,
        p: &Formula<M::State, M::Action>,
        until: Option<Instant>,
        report: &mut EngineReport,
    ) -> Result<Verdict, LassoFailure> {
        self.within(until)
            .poll()
            .map_err(LassoFailure::Interrupted)?;
        self.supported()?;
        let formula = Lowered::new(p)?;
        self.connect(&mut report.times, until)?;
        report.worker = self.worker.as_ref().map(|w| w.info.clone());
        let evaluate = Instant::now();
        let limits = self.within(until);
        let nodes = self
            .columns
            .prepare(self.rust.graph, self.rust.fs, &formula, &limits)
            .map_err(LassoFailure::Interrupted)?;
        report.times.evaluate = evaluate.elapsed();

        if let Some(t) = self.ask(Some(&nodes), until, &mut report.times)? {
            self.accept(&t, Some(p), &nodes, &limits, &mut report.times)?;
            // The violating run is itself fair.
            if matches!(self.feasible, Feasible::Unknown) {
                self.feasible = Feasible::Yes(None);
            }
            return Ok(Verdict::Violated(t));
        }
        // The property holds on every fair run. Is there one?
        if !self.rust.fs.is_empty() && matches!(self.feasible, Feasible::Unknown) {
            self.feasible = match self.ask(None, until, &mut report.times)? {
                Some(t) => {
                    self.accept(&t, None, &[], &limits, &mut report.times)?;
                    Feasible::Yes(Some(t))
                }
                None => Feasible::No,
            };
        }
        match &self.feasible {
            Feasible::No => Ok(Verdict::Inconclusive(Reason::NoFairBehavior)),
            Feasible::Yes(t) => {
                report.fair_run = t.clone();
                Ok(Verdict::Verified)
            }
            Feasible::Unknown => Ok(Verdict::Verified),
        }
    }

    fn deadline(&self) -> Option<Instant> {
        let timeout = self
            .options
            .timeout
            .and_then(|d| Instant::now().checked_add(d));
        [self.rust.graph.limits.deadline, timeout]
            .into_iter()
            .flatten()
            .min()
    }
    /// The limits that matter once the graph is there, with the deadline of this query.
    fn within(&self, until: Option<Instant>) -> Limits {
        Limits {
            deadline: until,
            cancel: self.rust.graph.limits.cancel.clone(),
            ..Limits::default()
        }
    }
    /// Refuse limits that only the Rust engine can enforce, before anything runs.
    fn supported(&self) -> Result<(), LassoFailure> {
        let l = &self.rust.graph.limits;
        for (set, name) in [
            (l.product_nodes.is_some(), "product_nodes"),
            (l.product_edges.is_some(), "product_edges"),
            (l.bytes.is_some(), "bytes"),
        ] {
            if set {
                return Err(LassoFailure::Unsupported(format!(
                    "Lasso cannot enforce Limits::{name}. Explore without it, and bound the worker with a \
                     deadline or with memory limits of the operating system"
                )));
            }
        }
        Ok(())
    }
    /// Make sure a worker holds the graph.
    fn connect(&mut self, times: &mut Times, until: Option<Instant>) -> Result<(), LassoFailure> {
        // It may have died since the last query.
        if self.worker.as_mut().is_some_and(Worker::alive) {
            return Ok(());
        }
        self.worker = None;
        let cancel = self.rust.graph.limits.cancel.clone();
        let start = Instant::now();
        let path = worker::locate(self.options.executable.as_deref())?;
        let mut worker = Worker::start(path, cancel, until)?;
        times.startup = start.elapsed();
        let encode = Instant::now();
        let frame = worker::graph_frame(self.ids(worker.session), self.rust.graph)?;
        times.encode += encode.elapsed();
        let wait = Instant::now();
        let load = worker.load(frame, self.rust.graph, until)?;
        times.load = load;
        times.transport += wait.elapsed().saturating_sub(load);
        self.worker = Some(worker);
        Ok(())
    }
    fn ids(&self, session: u64) -> Ids {
        Ids {
            session,
            graph: self.graph,
            query: self.queries,
        }
    }
    /// One search by Lasso. Without a formula it looks for a fair run.
    fn ask(
        &mut self,
        nodes: Option<&[query::Node]>,
        until: Option<Instant>,
        times: &mut Times,
    ) -> Result<Option<Trace>, LassoFailure> {
        self.queries += 1;
        let Some(session) = self.worker.as_ref().map(|w| w.session) else {
            return Err(LassoFailure::Exited("it is gone".into()));
        };
        let ids = self.ids(session);
        let worker = self.worker.as_mut().unwrap();
        let encode = Instant::now();
        let mut frames = self.columns.unsent(ids, &mut worker.columns);
        frames.push(worker::check_frame(ids, self.rust.fs, nodes));
        times.encode += encode.elapsed();
        let wait = Instant::now();
        let answer = worker.check(ids, frames, until)?;
        times.parse += answer.parse;
        times.check += answer.check;
        times.transport += wait.elapsed().saturating_sub(answer.parse + answer.check);
        Ok(answer.trace)
    }
    fn accept(
        &self,
        t: &Trace,
        p: Option<&Formula<M::State, M::Action>>,
        nodes: &[query::Node],
        limits: &Limits,
        times: &mut Times,
    ) -> Result<(), LassoFailure> {
        let start = Instant::now();
        let (g, fs) = (self.rust.graph, self.rust.fs);
        let result = self
            .problem(t, p, limits)
            .and_then(|found| Ok((found, self.columns.impure(g, fs, nodes, t, limits)?)));
        times.validate += start.elapsed();
        match result.map_err(LassoFailure::Interrupted)? {
            // If a predicate changed its mind, the trace is not to blame.
            (_, Some(name)) => Err(LassoFailure::Impure(name)),
            (Some(m), None) => Err(LassoFailure::InvalidTrace(m.into())),
            (None, None) => Ok(()),
        }
    }
    /// What is wrong with a trace? Without a formula, it only has to be a fair run.
    fn problem(
        &self,
        t: &Trace,
        p: Option<&Formula<M::State, M::Action>>,
        limits: &Limits,
    ) -> Result<Option<&'static str>, Reason> {
        let g = self.rust.graph;
        if t.cycle.is_empty() {
            return Ok(Some("its cycle is empty"));
        }
        if !g.connected(t) {
            return Ok(Some(
                "it is not a closed walk along existing slots from an initial state",
            ));
        }
        limits.poll()?;
        if !g.fair(t, self.rust.fs) {
            return Ok(Some("it violates a fairness assumption"));
        }
        if let Some(p) = p {
            if g.holds_within(t, p, limits)? != Some(false) {
                return Ok(Some("it satisfies the formula"));
            }
        }
        limits.poll()?;
        if self.replay.is_some_and(|replay| !replay(g, t)) {
            return Ok(Some("the model does not replay it"));
        }
        Ok(None)
    }
    fn save(
        &self,
        directory: &std::path::Path,
        p: &Formula<M::State, M::Action>,
        report: &BackendReport,
    ) -> std::io::Result<PathBuf> {
        bundle::save(
            directory,
            self.rust.graph,
            self.rust.fs,
            &self.columns,
            p,
            report,
        )
    }
}

#[cfg(test)]
mod tests;
