# Worker protocol, version 1

The Rust library starts `stateright-lasso`, writes requests to its standard input and reads answers from its standard output. Standard error carries diagnostics only. The worker opens no files and no network connections. It exits when its input ends, even in the middle of a search, so it does not outlive its caller.

Rust side: [`worker.rs`](../../src/temporal/lasso/worker.rs) and [`query.rs`](../../src/temporal/lasso/query.rs). Lean side: [`Main.lean`](Main.lean) decodes and encodes, [`Bridge.lean`](Bridge.lean) holds the query and its proofs.

## Frames

Integers are unsigned and little-endian. Every frame has this form.

| Bytes | Field |
|---:|---|
| 8 | length of everything after this field, at least 25 |
| 1 | kind |
| 8 | session, chosen at random for each worker process |
| 8 | graph, chosen at random for each Rust session |
| 8 | query, a counter |
| rest | payload |

An answer repeats the three numbers of its request. Rust accepts an answer only if all three match the request it is waiting for, so an old or duplicated answer is an error, never a verdict. The worker accepts at most 16 GiB in a frame and Rust at most 1 GiB. Both read in pieces, so a false length costs no more memory than the bytes that arrive. Both check that a payload has exactly the length its contents call for.

| Kind | Request | Payload | Answer |
|---:|---|---|---|
| 1 | hello | `stateright-lasso`, protocol u32 | 129 |
| 2 | graph | states u64, steps u64, roots u64, roots u32 each, row lengths u32 each, targets u32 each in row order, one stutter bit per step | 130 |
| 3 | column | number u32, kind u8 (0 per state, 1 per step), one bit per state or step | none |
| 4 | keep | number u32 of columns to keep. The others are forgotten | none |
| 5 | check | purpose u8 (0 property, 1 is there a fair run), classes u32, then for each: strong u8, enabled u32, taken u32. Nodes u32, then for each: operator u8, a u32, b u32 | 133 |
| 6 | finish | empty. The worker exits after answering what came before. Without this frame the end of the input means that nobody waits any longer, and unanswered requests are dropped | none |

| Kind | Answer | Payload |
|---:|---|---|
| 129 | ready | protocol u32, then as u32 length and UTF-8: Lasso revision, Lean version, source digest, target |
| 130 | loaded | states u64, steps u64, nanoseconds u64 |
| 133 | answer | nanoseconds decoding and lifting u64 and checking u64, outcome u8 (0 none, 1 a run), product states explored u64, prefix length u64, cycle length u64, then state u32 and slot u32 for each step |
| 255 | error | u32 length and UTF-8. The worker then exits |

Columns are numbered from 0 in the order they are sent. Bit i is bit i mod 8 of byte i div 8, and unused bits are zero. Operators are 0 false, 1 true, 2 atom (a is a column), 3 not, 4 and, 5 or, 6 next, 7 until, 8 release. Operands refer to earlier nodes and the last node is the formula, so a shared subformula is sent once.

From its first release on, a change to any of this needs a new protocol number here, in `worker.rs` and in `Main.lean`. The digest in the ready message covers the five files `setup.sh` builds from. The library refuses a worker whose digest, Lasso revision or protocol differs from its own.

## What each Rust concept becomes

| Rust | Lean | Invariant | Tested by |
|---|---|---|---|
| state number | the same number | all of `Graph::states`, never merged | `Raw.check`, loaded counts |
| initial states | `Raw.roots` | the same list | `several_roots_and_terminal_states`, `only_some_initial_states_have_fair_runs` |
| row and slot | `offsets`, step number `offset s + slot` | rows in order, every step kept, duplicates included | `parallel_steps_keep_their_identity`, `violated_sound` |
| `Mode::Terminal`, `Mode::Tlc` | nothing | Rust has already added the stutters, so every row is nonempty and Lasso's own completion never applies. `Raw.check` requires it | `strong_fairness_is_stronger_than_weak` in both modes, `a_real_self_loop_is_not_a_stutter` |
| stutter step | a step with its bit set | leads back to its source | `loadGraph` |
| `Formula::state` | even atom, read at the source | one column per predicate, keyed by identity and not by name | `atoms_are_told_apart_by_predicate_not_name` |
| `Formula::step` | odd atom, contributed by the step | evaluated on (source, action or none, target) of every step, stutters included | `a_real_self_loop_is_not_a_stutter`, `next_and_positions` |
| derived operators | the core operators they are made of in Rust | `ltl.rs` defines them | `single_runs_against_the_definitions` |
| `Fairness::weak` | `F G enabled → G F taken` | see below | `Fair.formula_iff`, `strong_fairness_is_stronger_than_weak` |
| `Fairness::strong` | `G F enabled → G F taken` | see below | the same |
| several classes | their conjunction implies the property | `assuming_iff` | `random_models_formulas_and_fairness` |
| `NoFairBehavior` | no counterexample to `conjunction → false`, so no path is fair | `infeasible_sound` | `infeasible_assumptions_verify_nothing` |
| `Trace` | Lasso's stem and loop, as slots | validated in Rust | every violation in every test, `lasso_faults` |

`taken` holds on real steps that the class accepts and never on a stutter. `enabled` holds where some step of the row is taken, unless the class overrides it with a predicate. Both are what `Graph::fair` computes.

## The entry point in Lasso

`run` calls `modelCheckFairRoutedOfStep`, which picks between two verified searches. Its theorems have side conditions, which `Bridge.lean` proves for every loaded graph.

| Condition | Why it holds |
|---|---|
| finitely many reachable states | every target is an entry of a finite array (`system_finite`) |
| every atom a step contributes is marked by `isStep` | step columns become odd atoms and state columns even ones (`system_steps`) |
| lawful equality and hashing | states and atoms are `Nat` |
| the system is total | `Raw.check` requires nonempty rows (`mem_steps`) |

`Raw.check` decides once per graph that it is closed, total and correctly lifted. Its result is a hypothesis of the theorems, so they need no proof about the code that chooses the lifting. It does not check that parallel steps with different labels lead to different lifted states. `slotOf` in `Main.lean` checks this for the steps of a reported run, when it looks up their slots.

The conclusions are stated for infinite paths of the exported graph, given as state and slot at each position.

* `verified_sound`: if the worker finds no fair counterexample, every path that satisfies all fairness classes satisfies the formula.
* `infeasible_sound`: if it finds no fair run, no path satisfies all fairness classes.
* `violated_sound` and `feasible_sound`: if it finds one, such a path exists and passes through the reported states. They do not say that the reported slots are those of that path. Rust checks the reported trace itself, slots included, before it returns it.

The build fails if one of these depends on anything beyond `propext`, `Classical.choice` and `Quot.sound`.

## Parallel steps

Lasso reports a counterexample as a sequence of states. If two steps have the same endpoints, that sequence does not say which was taken, and the run whose existence Lasso proves may use a different one on each lap. With two self-loops `r` and `g`, `G F r ∧ G F g` holds on a run through one state, but only if it alternates.

So the worker tells such steps apart by their bits in the step columns of the query. Those with the same bits as the first of the group keep their target. Every other pattern leads to a clone of the target, which has the row and the state columns of the original. Two consecutive states then determine the labels of the step between them, and a run that needs steps with different labels visits different clones. One step remains one step, no state is inserted, and `X` is unaffected. Paths start in the originals. At the closing step of the cycle the same clone appears at both ends, so the loop closes on a step with the labels it was entered by.

Steps with the same ends and the same bits are interchangeable for this query: replacing one by another changes no atom and no fairness class at any position. A counterexample names the first of them, and Rust checks that very slot against the original predicates like any other. If the action matters to you, some predicate of the query has to depend on it.

The cost is one extra state for each target and surplus pattern in a row, each with its own copy of the target's row, so k patterns of self-loops on one state cost about k². It is nothing at all for a query whose step predicates do not separate parallel steps. In `Mode::Tlc` every real self-loop is parallel to the stutter, and a fairness class that takes it separates them. The lifted graph is kept for the next query with the same step columns. In rows of more than eight steps the bridge also lists interchangeable steps only once (`row`, `mem_row`), because Lasso takes quadratic time in equal ones.

Lasso's `loop` begins with the state where the cycle starts and then lists the cycle, whose last state steps back to its first. The prefix is therefore the steps along `stem`, and the cycle is the steps along `loop.tail` and back to its head. The automaton component is dropped. That can repeat system states but never drops a step.
