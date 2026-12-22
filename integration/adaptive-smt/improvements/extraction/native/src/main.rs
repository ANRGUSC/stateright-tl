//! Runs the generated copies of the pinned upstream methods: single calls for the
//! differential tests, and depth-free Stateright BFS over the closed systems.
use stateright::{Checker, Model, Property};
use std::fmt::Debug;
use std::hash::Hash;
use std::io::{BufRead, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::Arc;

type Tokens<'a> = std::str::SplitWhitespace<'a>;

/// Flat text form of a state: scalars in declaration order, enums by position.
trait Io: Sized {
    fn load(t: &mut Tokens) -> Self;
    fn dump(&self, out: &mut String);
}
macro_rules! int_io {
    ($($t:ty)*) => {$(impl Io for $t {
        fn load(t: &mut Tokens) -> Self { t.next().unwrap().parse().unwrap() }
        fn dump(&self, out: &mut String) { *out += &format!(" {self}") }
    })*};
}
int_io!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);
impl Io for bool {
    fn load(t: &mut Tokens) -> Self {
        t.next().unwrap() == "1"
    }
    fn dump(&self, out: &mut String) {
        *out += if *self { " 1" } else { " 0" }
    }
}
impl Io for () {
    fn load(_: &mut Tokens) -> Self {}
    fn dump(&self, _: &mut String) {}
}

fn attempt<S: Io, R: Io>(mut s: S, f: impl FnOnce(&mut S) -> R) -> String {
    match catch_unwind(AssertUnwindSafe(|| f(&mut s))) {
        Ok(r) => {
            let mut out = String::from("ok");
            s.dump(&mut out);
            r.dump(&mut out);
            out
        }
        Err(_) => "panic".into(),
    }
}

trait System: Clone + Debug + Hash + Eq + Send + Sync + 'static {
    /// How many of the two inputs each event uses.
    const EVENTS: &'static [u32];
    fn init() -> Self;
    fn step(&mut self, kind: u8, x: u64, y: u64) -> bool;
    fn safe(&self) -> bool;
}

include!(env!("EXTRACTED"));

struct Case<S> {
    inputs: u64,
    /// Set by next_state when a bounded run generates an unsafe successor.
    violated: Option<Arc<AtomicBool>>,
    marker: std::marker::PhantomData<S>,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
enum State<S> {
    Live(S),
    Panicked,
}

impl<S: System> Model for Case<S> {
    type State = State<S>;
    type Action = (u8, u64, u64);
    fn init_states(&self) -> Vec<Self::State> {
        vec![State::Live(S::init())]
    }
    fn actions(&self, s: &Self::State, out: &mut Vec<Self::Action>) {
        if let State::Live(_) = s {
            for (kind, &used) in S::EVENTS.iter().enumerate() {
                for x in 0..if used > 0 { self.inputs } else { 1 } {
                    for y in 0..if used > 1 { self.inputs } else { 1 } {
                        out.push((kind as u8, x, y))
                    }
                }
            }
        }
    }
    fn next_state(&self, s: &Self::State, (kind, x, y): Self::Action) -> Option<Self::State> {
        let State::Live(s) = s else { return None };
        let mut t = s.clone();
        let next = match catch_unwind(AssertUnwindSafe(|| t.step(kind, x, y))) {
            Ok(true) => State::Live(t),
            Ok(false) => return None,
            Err(_) => State::Panicked,
        };
        if let Some(violated) = &self.violated {
            if !matches!(&next, State::Live(t) if t.safe()) {
                violated.store(true, Relaxed);
            }
        }
        Some(next)
    }
    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::<Self>::always("safe", |_, s| match s {
            State::Live(s) => s.safe(),
            State::Panicked => false,
        })]
    }
}

/// depth 0 explores to a fixpoint. The initial state is at Stateright depth 1, and a target of
/// t expands and evaluates only states of depth below t. So a target of depth + 1 generates all
/// states within `depth` events, and the last layer is evaluated as it is generated.
fn bfs<S: System>(inputs: u64, depth: usize) -> String {
    let violated = Arc::new(AtomicBool::new(false));
    let out = search::<S>(inputs, depth + usize::from(depth > 0), &violated);
    if out.starts_with("PASS") && violated.load(Relaxed) {
        // One more level makes Stateright evaluate the last layer itself and report the path.
        let out = search::<S>(inputs, depth + 2, &violated);
        assert!(out.starts_with("FAIL"));
        return out;
    }
    out
}

fn search<S: System>(inputs: u64, target: usize, violated: &Arc<AtomicBool>) -> String {
    let case = Case::<S> {
        violated: (target > 0).then(|| violated.clone()),
        inputs,
        marker: std::marker::PhantomData,
    };
    let mut builder = case.checker().threads(1);
    if target > 0 {
        builder = builder.target_max_depth(target);
    }
    let c = builder.spawn_bfs().join();
    if let Some(path) = c.discovery("safe") {
        let flat: Vec<String> = path
            .into_actions()
            .iter()
            .map(|(k, x, y)| format!("{k},{x},{y}"))
            .collect();
        return format!("FAIL {}", flat.join(" "));
    }
    assert!(c.is_done());
    let (states, edges) = (c.unique_state_count(), c.state_count());
    format!("PASS states={states} generated={edges}")
}

/// Exit through the property: the last state must be the first unsafe one.
fn replay<S: System>(actions: &[String]) -> String {
    let case = Case::<S> {
        violated: None,
        inputs: u64::MAX,
        marker: std::marker::PhantomData,
    };
    let mut s = State::Live(S::init());
    let mut out = String::new();
    for (i, a) in actions.iter().enumerate() {
        let v: Vec<u64> = a.split(',').map(|x| x.parse().unwrap()).collect();
        s = case
            .next_state(&s, (v[0] as u8, v[1], v[2]))
            .expect("disabled event");
        let safe = matches!(&s, State::Live(t) if t.safe());
        out += &format!("{a} -> {s:?}\n");
        if safe == (i + 1 == actions.len()) {
            return out + "NOT REPRODUCED";
        }
    }
    out + "VIOLATION"
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let args: Vec<String> = std::env::args().collect();
    match args[1].as_str() {
        // stdin lines: module Type::method state... args...
        "calls" => {
            let mut out = std::io::BufWriter::new(std::io::stdout().lock());
            for line in std::io::stdin().lock().lines() {
                let line = line.unwrap();
                writeln!(out, "{}", call(&mut line.split_whitespace())).unwrap();
            }
        }
        "bfs" => println!(
            "{}",
            run_bfs(&args[2], args[3].parse().unwrap(), args[4].parse().unwrap())
        ),
        "stub" => println!("{}", check_stub()),
        "replay" => println!("{}", run_replay(&args[2], &args[3..])),
        _ => panic!("unknown command"),
    }
}
