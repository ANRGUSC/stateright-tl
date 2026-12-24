# All violations, grouped

`invariant`, `check` and the other checks stop at the first violation. That answers whether a property holds. If it does not, a second fault can hide behind the first until that one is fixed. The functions here go on and sort what they find into groups, by a rule you supply.

| Property | First violation | Violations in groups | Are the groups all there are? |
|---|---|---|---|
| state invariant | `invariant` | `invariant_violations` | yes |
| step invariant | `step_invariant` | `step_violations` | yes |
| no deadlock | `deadlocks` | `deadlock_violations` | yes |
| LTL with fairness | `check` | `sample_violations`, an overview | not known, unless there are none |
| | | `all_violations`, with a rule that is also a formula | yes, or it says so |

Nothing about the existing checks changes, and a verdict still comes from them.

## Invariants

An invariant usually fails in many states for few reasons. So one violation is not a state but a *step* from a state where the invariant holds to one where it fails. The action of that step is a good name for the group.

```rust
use stateright::{Model, temporal::*};

/// Two clients and a lock. Both `barge` and `expire` break mutual exclusion.
struct Lock;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Act { Acquire(usize), Release(usize), Barge(usize), Expire }
impl Model for Lock {
    /// Who is in the critical section, and whether the lock is taken.
    type State = ([bool; 2], bool);
    type Action = Act;
    fn init_states(&self) -> Vec<Self::State> { vec![([false; 2], false)] }
    fn actions(&self, s: &Self::State, out: &mut Vec<Act>) {
        for i in 0..2 {
            if s.0[i] { out.push(Act::Release(i)) }
            if !s.0[i] && !s.1 { out.push(Act::Acquire(i)) }
            if !s.0[i] && s.0[1 - i] { out.push(Act::Barge(i)) }
        }
        if s.1 { out.push(Act::Expire) }
    }
    fn next_state(&self, s: &Self::State, a: Act) -> Option<Self::State> {
        let mut t = *s;
        match a {
            Act::Acquire(i) => t = ({ t.0[i] = true; t.0 }, true),
            Act::Release(i) => t = ({ t.0[i] = false; t.0 }, false),
            Act::Barge(i) => t.0[i] = true,
            Act::Expire => t.1 = false,
        }
        Some(t)
    }
}

let graph = Graph::explore(&Lock, Mode::Terminal, Limits::default()).unwrap();
let exclusive = |s: &([bool; 2], bool)| s.0 != [true; 2];

// Stops at one of them.
assert!(matches!(graph.invariant(exclusive), Verdict::Violated(_)));

let all = graph.invariant_violations(exclusive, |_, action, _| match action {
    Some(Act::Barge(_)) => "barge",
    Some(Act::Acquire(_)) => "acquire after expiry",
    other => panic!("{other:?}"),
});
assert_eq!(all.groups.len(), 2);
assert_eq!(all.coverage, Coverage::Complete);
for group in &all.groups {
    println!("{}: {} steps", group.key, group.seen);
    println!("{}", graph.display(&group.trace).unwrap());
}
```

* **`trace`** is a shortest way to such a step that breaks nothing earlier. It replays like any other trace.
* **`seen`** counts the steps, so parallel steps count each.
* **`follows`** marks a group whose steps can be reached only through an earlier violation. It may be a consequence. It may also be a fault that the earlier one hides.
* The action is `None` if an initial state fails. A deadlock counts once for each step into it, a step invariant once for each step that fails.

`Coverage::Complete` means that every violation is in a group. That is a scan of the explored graph and [not verified](verified.md), like `invariant` itself.

## Temporal properties

```rust,ignore
let found = graph.sample_violations(&property, &fairness, workers, |trace| {
    // Any function of the trace. Here, the action after which the invariant fails.
    let broke = graph.first_step(trace, |s, _, t| ok(s) && !ok(t));
    broke.and_then(|(_, action, _)| action.map(kind))
});
```

A violating run is infinite and there can be infinitely many. `sample_violations` finds one in every strongly connected component of the product with the formula that has any. Two faults in the same component show up as one, whichever the search meets. **So this is an overview and can miss groups.** It says `Coverage::AtLeast` whenever it finds something.

The search is the one behind `check_parallel`, which is not verified. This matters less than it seems:

* Each trace is checked with `fair` and `holds` before your rule sees it, so a violation that is reported is one.
* If the search finds nothing, `Graph::check` decides. Only its `Verified` gives `Coverage::Complete`, so `verified()` rests on the verified kernel.

The result does not depend on the number of workers. Interruption gives `Coverage::Stopped` with the groups found so far, and assumptions that no run meets give `Stopped(NoFairBehavior)`.

### Is that all of them?

`all_violations` answers this. It takes a `Rule`: a name for each counterexample, and the same as a formula, so that the checker can be asked for a violation *outside* the groups found.

```rust,ignore
// By the action that first breaks the invariant.
let rule = Rule::first_break(ok, |_, action, _| action.map(kind));
let all = graph.all_violations(&property, &fairness, &rule, 100, workers);
if all.coverage == Coverage::Complete { /* no violation has another key */ }
```

1. Check the property. If it holds, there is nothing.
2. Otherwise take the groups that the overview sees.
3. Check "the property holds, or the run is in a group found". A counterexample is a new group. Repeat until this is `Verified`.

The checks are `Graph::check`, so **`Complete` rests on the verified kernel**, and on the rule. The overview only saves time. With `max` groups found and more to come, the answer is `AtLeast`.

| Rule | Key | `None` |
|---|---|---|
| `Rule::first_break(ok, kind)` | the step that first breaks an invariant | it never breaks |
| `Rule::first_step(test, kind)` | the first step that passes a test | no such step |
| `Rule::settles(kind)` | what stays true of the state from some point on | it changes forever |
| `Rule::new(name, member)` | your own | |

With your own rule, `member(keys)` must hold on exactly the runs whose key is in `keys`. If it does not cover a run that you gave the key, the result is `Stopped(Invalid)`. If it covers runs with *other* keys, nothing notices, and these groups are missing from a list that calls itself complete. Put the set of keys into the predicates of one formula, as the ready-made rules do. A disjunction with one formula for each key can make the product grow exponentially.

`all_violations_with` does the same with a checker that you pass, without the overview. For instance with `check_parallel`, or an engine outside this crate. Counterexamples are checked, `Verified` is believed.

### Choosing a rule

The groups are only as good as the rule, and a group is not the same as a bug. Useful rules are the action that broke something, the state in which the run comes to rest, or which processes still take steps in the cycle. Different faults behind the same key stay together.

## What it costs

[Malachite's consensus driver](../../integration/malachite/README.md) on two threads at 2.3 GHz, milliseconds, one run each. The property is that some validator decides, with honest steps weakly fair. Groups are by what the validators have locked when the run comes to rest.

| Configuration | States | `invariant` | `invariant_violations` | `check` | `sample_violations` | `all_violations` | Groups |
|---|---:|---:|---:|---:|---:|---:|---:|
| no relay, 5 rounds | 694,774 | 46 | 102 | 603 | 1,703 | 2,811 | 20 |
| two validators faulty, 0 rounds after the first | 1,077,885 | 85 | 140 | 1,283 | 3,164 | 7,065 | 9 |
| broken: decides the first proposal | 657,054 | 49 | 88 | 598 | 1,533 | 2,787 | 18 |
| correct, one round | 10,136 | 1 | 1 | 5 | 19 | 4 | 0 |

`check` gives one trace on the first of these. The overview shows 20 ways to get stuck, and `all_violations` that there are no others. In all three the overview had missed nothing. One check for each group instead, as `all_violations_with` does, took 13.0, 20.9 and 13.6 seconds. Agreement holds in all four, so there `invariant` had to visit every state as well. If an invariant fails early, `invariant` returns at once and `invariant_violations` still looks at the whole graph.

```sh
python integration/malachite/run.py ../malachite -- groups \
  faulty=0001 sched=turn early=0 nil=0 anyround=0 limit=5000000 rounds=5 adversary=4 relay=0 rcert=0
```

## Tests

`cargo test --features temporal --test violations --test exclude`

* a model with three seeded faults: each of the eight combinations gives exactly the groups of the faults that are present
* 20,000 random models: keys, counts, `follows` and the length of each trace equal those of a brute-force computation
* 20,000 random models, formulas and fairness assumptions: `sample_violations` finds something exactly if `check` does, every trace is genuine, and one, two and five workers give the same result
* on 300 random models with three rules: `all_violations` lists exactly the keys of all violating lassos with up to three steps before the cycle and three in it, 11 million of them, and the same without the overview. A longer run on 1,300 models and 138 million lassos agreed as well
* rules that are wrong, checkers that return wrong traces, limits, interruption and assumptions that no run meets: never `Complete`
* `validation/checker_mutants.py` breaks this code in nine ways
