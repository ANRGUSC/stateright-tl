# Malachite one-round schedules

The extractor reads [step.rs](step.rs), a hand-written scalar Rust projection. It does not analyze the upstream generic Driver, its dynamic collections, trait dispatch or event loop. No graph, state table or precomputed trace feeds the solvers. Native validation runs the full pinned Driver on three honest validators using the [existing harness](../../../malachite/README.md). The fourth validator is silent. This is a restricted positive-round workload, not a claim about all schedules or Byzantine consensus.

Start with twelve zero words. Each input is 0, 1 or 2. The first supplies value 1, 2 or 1 respectively to proposer v0. Thereafter it selects a receiver. Each validator processes its own sends locally. Once the two peers have received proposals, the scheduler allows peer prevotes, then peer precommits once all three have precommitted. Each receiver gets missing votes in ascending sender order. A blocked choice stutters. There are no timers, equivocations, other rounds or packet losses. Each receiver can advance through five stages, so 15 productive inputs suffice for three decisions. Stuttering can postpone progress indefinitely.

The projection counts completed proposal and peer vote deliveries per receiver, tracks the proposal value, whether all have precommitted, three locks, three decisions and a violation bit. Check agreement and a matching lock on non-nil precommit. The control replaces the lock assignment in the scalar model and uses the existing never-locks source mutation in the pinned state machine. The earliest missing lock is reachable at input five. Absence of a violation in the clean scalar model does not prove the native implementation correct. Its value and lock equations assume the intended behavior on this restricted schedule.

From this directory, use Python 3.10+, curl, tar and Rust 1.90. Run the clean and mutant differential suites, then supply a solver witness to the mutant.

```sh
python3 check.py
python3 check.py 1 0 1 2 0 0
```

The first argument selects clean (0) or mutated (1). Remaining arguments are solver inputs. The script reuses the pinned archive and manifest builder from the consensus experiment, without running its graph exporter. Set MAL_TARGET to override the build cache. Native event selection reads active driver snapshots, checks each action against Model::actions and executes Model::next_state. Every input checks all twelve words against native observations. Each build gets three complete decision schedules and 64 deterministic pseudo-random schedules of length 48. Differential agreement is empirical and does not establish projection equivalence.

For independent post-solver validation run `MAL_EXHAUSTIVE=1 python3 check.py`. This walks every productive schedule without deduplication, also checking each blocked input at every prefix. No validation state is fed to extraction or solving. Three initial application inputs, two proposal orders and 90 interleavings each for prevotes and precommits give 48,600 complete paths per build. At decision the native harness discards vote history. The observer uses the decision as evidence of completed stages under the delivery barriers and reads the retained lock directly. Explicit witness mode requires a violating endpoint on the mutant and a safe endpoint on clean.
