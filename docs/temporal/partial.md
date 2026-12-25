# Bugs from a model that is too large

`Graph::explore` gives the whole reachable graph or an error. If a limit is reached it discards everything, because no property can be verified on a part. A part can still contain a bug. `Partial::explore` keeps it.

```rust
use stateright::{Model, temporal::*};

/// A ticket counter that never stops, with a bug at 1000 and a client that can wait forever.
struct Tickets;
impl Model for Tickets {
    type State = (u64, bool);
    type Action = &'static str;
    fn init_states(&self) -> Vec<Self::State> { vec![(0, false)] }
    fn actions(&self, _: &Self::State, out: &mut Vec<Self::Action>) { out.extend(["next", "wait"]) }
    fn next_state(&self, s: &Self::State, a: Self::Action) -> Option<Self::State> {
        Some(if a == "next" { (s.0 + 1, false) } else { (s.0, true) })
    }
}

let limits = Limits { states: Some(10_000), ..Limits::default() };
let part = Partial::explore(&Tickets, Mode::Terminal, limits).unwrap();

// A bug among the states seen is a bug.
let Verdict::Violated(trace) = part.invariant(|s| s.0 != 1000) else { panic!() };
assert!(part.replay(&trace));
// So is a run that never reaches its goal.
let goal = Formula::state("ten", |s: &(u64, bool)| s.0 >= 10).eventually();
assert!(matches!(part.check(&goal, &[]), Verdict::Violated(_)));
// No bug among them says nothing, and the answer gives the reason.
assert_eq!(part.invariant(|s| s.0 != 1_000_000), Verdict::Inconclusive(Reason::States));
```

**`Partial` is a type of its own, and none of its checks can return `Verified`.** Not even if nothing was cut off. Then `Partial::complete` gives the `Graph`, which can.

| Check | Finds | Otherwise |
|---|---|---|
| `invariant`, `step_invariant`, `deadlocks` | `Violated` | `Inconclusive`, with what was cut off first |
| `reach` | `Witness` | same |
| `check`: LTL with fairness | `Violated` | same |

## What is left out

Exploration is breadth first, so the part has the states nearest to the initial ones.

| Cut by | What happens |
|---|---|
| `states`, `depth` | New states beyond the limit are left out. The states there are still expanded, which finds steps among them. |
| the model's boundary | States outside are left out. |
| `edges`, `bytes`, deadline, cancellation | Exploration ends where it is. |

A state that may lack a step is **open**, see `Partial::open`. Everything else is as in the whole graph.

After a deadline or a cancellation the checks would end at once for the same reason. Give the graph new limits first: `part.with_limits(Limits::default())`.

## Why a finding holds for the whole model

* **Paths.** All steps in the part are steps of the model. So a path to a bad state is genuine.
* **Deadlocks.** Only a state that is not open counts, and all its steps are known. An open state without steps is not a deadlock, and gets no stutter step either.
* **Infinite runs.** Whether a run is fair depends on what is enabled in the states of its cycle. If that is read off the steps, a missing step could make an unfair run look fair. So the cycle may not contain open states. The path to it may. If all fairness classes have an explicit `enabled` predicate, or there are none, open states may be in the cycle as well.

The last rule is one more strong fairness class in the input of the [verified search](verified.md), enabled in open states and never taken. The kernel is unchanged, and its theorem on counterexamples covers it: the trace is fair to every class. It is then checked with `fair` and `holds` as usual. Which states are open is determined by unverified code, like exploration in general.

## What it does not find

`check` looks for an infinite run, so a bug whose cycles all leave the part stays hidden. If a finite path already shows the problem, use an invariant.

Deep bugs stay hidden as well. [Malachite's consensus driver](../../integration/malachite/README.md), with the property that some validator decides if honest steps are weakly fair:

| Configuration | Whole graph | Part | Explore | Check | Found |
|---|---|---:|---:|---:|---|
| two validators faulty, budget of 6 messages | over 1,500,000 states | 300,000 | 4.4 s | 0.24 s | yes, 4 steps |
| two validators faulty, budget of 12 | not tried | 300,000 | 6.4 s | 0.20 s | yes, 4 steps |
| one faulty, no relay | 694,774 states, violated after 113 steps | 300,000 | 2.3 s | 0.20 s | no |
| same | | 690,000 | 6.1 s | 0.47 s | no |

```sh
python integration/malachite/run.py ../malachite -- partial \
  faulty=0011 sched=turn early=0 nil=0 anyround=0 limit=300000 rounds=1 adversary=6 relay=0 rcert=0
```

## Tests

`cargo test --features temporal --test partial`

* 20,000 random models, formulas and fairness assumptions, each cut by one of four limits or the boundary: open states are exactly those that lack a step, every trace of the four kinds is a violation, and fair, in the whole graph, and nothing is missed if nothing was cut off. A run with a million models agreed as well
* the step that would make a class enabled lies beyond the limit, a state at the edge looks like a deadlock, a loop behind an open state
* every kind of limit, deadlines, excluded initial states
* `validation/checker_mutants.py` breaks this code in five ways
