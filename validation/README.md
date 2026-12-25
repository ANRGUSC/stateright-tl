# Reproduce the validation

Use Rust 1.90.0, Python 3.12, Java 21. Run from the crate root. The Rust executable reads newline-delimited JSON. Python invokes the actual TLC CLI in a fresh temporary directory for each case. The jar is external.

```sh
cargo test
cargo test --features temporal
cargo build --features temporal --example finite
export TLC_JAR="$PWD/target/tla2tools.jar"
curl -fLsS https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar -o "$TLC_JAR"
echo "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88  $TLC_JAR" | sha256sum -c -
python3 validation/oracle.py
python3 validation/scenarios.py --export
JOBS=6 python3 validation/compare.py 2048
```

TLC 2.19 rev 5a47802, one worker per JVM, FP polynomial 0, seed 237. Reduce JOBS on small machines. Unexpected output, process failure or timeout fails the run. A discrepancy invokes deletion shrinking over edges, fairness, initials and predicate members and writes discrepancy.json. Keep the original case too. Recheck using the same tool versions. The named cases export Check.tla, Check.cfg and case.json under target/tla. To inspect a single case use

```sh
target/debug/examples/finite < target/tla/alternating-bit/case.json
(cd target/tla/alternating-bit && java -cp "$TLC_JAR" tlc2.TLC -fp 0 -workers 1 Check)
```

## Translation

A JSON edge is [from, label, to]. x is the Rust state. The TLA+ variable a records the last real label and b toggles on every executed edge. This distinguishes self-actions and parallel labels from silent stutters for WF, SF and action recurrence. The projected Rust atoms ignore these auxiliary variables. Silent transitions keep all variables unchanged. Duplicate identical triples have the same observable semantics. Deadlock errors are disabled in these temporal comparisons. The graph exposes terminality separately. Terminal-only cases use WF_vars(Next) to rule out permanent stutter at a nonterminal. This preserves the chosen stutter-invariant formulas, not arbitrary X formulas.

TLC does not have primitive U, W or R here. For P U Q use a Boolean pending initially true that stays true exactly while every prior real source was P and not Q. Require eventually pending and Q. For weak until exclude a pending state satisfying neither. For release exclude the success of (!P U !Q), using the corresponding dual history bit. Stuttering does not change any first decisive valuation. The NoFairBehavior case checks satisfiability separately by asking whether all paths meet an impossible goal under an impossible recurrence assumption. The Rust model uses an always-enabled, never-taken weak pair. Both languages of fair paths are empty. Rust exposes this explicitly. The diagnostic is not counted as an ordinary verified property.

## Coverage and independent checks

* The generator selects one to six states, a nonempty root set, directed edges including parallel labels, two state valuations, an action class, up to three WF/SF pairs and one of twelve formula templates. Seed 237. This is template coverage, not exhaustive LTL equivalence.
* oracle.py independently enumerates nonempty recurrent vertex sets and uses repeated reachability closure within them, testing fairness via actual available internal events and disabled states. Silent loops permit singleton supports. For a finite bad prefix, derived action fairness always admits some extension by walking every edge of a reachable bottom SCC. The exhaustive family uses every two-vertex directed graph, nonempty root set and P valuation, label equal to source, Q={1}, no fairness or WF/SF of label 0, and all twelve templates. Random cases overlap the TLC campaign.
* tests/temporal.rs checks all 512 three-vertex graphs × 7 root sets × 8 P valuations under terminal completion against a least fixed point. tests/words.rs compares random nested formulas, including X, to direct lasso semantics on a single infinite word per deterministic graph. These do not rely on TLC.
* Cutoffs, cancellation, logical byte limits, empty initial sets, collision resolution and early failure before truncation are Rust-specific negative controls. No completed graph means no conclusion even on an initial invariant failure. TLC process failures are not semantic verdicts. There is no claimed mapping between TLC's JVM allocation limits, state constraints or depth options and the Rust budgets.
* Named protocol comparisons use small control graphs with explicit labels. They test temporal reasoning about those abstractions. Independent extraction from hardware is outside this test.

## Benchmarks

Use a separate clean checkout of ab8c8be9341505e0f71edbe5dd88ed275bd976a4 at ../upstream or set UPSTREAM. The script copies examples/temporal_bench.rs there if absent. Run python3 validation/bench.py on Linux without a concurrent TLC workload. Each measurement is a fresh release-mode process. VmHWM is the process high-water RSS, including runtime overhead. The benchmark generates i→(2i+1) mod N and i→(2i+2) mod N. Safety checks range. DFS and parallel search for F(last), fair adds weak scheduling of the first action, and LTL checks GF(in range) over the whole product. These properties do different work. Only the three safety configurations compare the same task.

## Mutation and evidence runs

```sh
cargo build --features temporal --example mutations
python3 validation/mutations.py
cargo run --features temporal --example wireless
python3 validation/evidence.py
```

The control-model suite emits the same graph for the TLC interpretation of each fault. The three columns measure legacy BFS safety, FG(done) on terminal completion, and FG(done) in TLC mode with weak service fairness excluding Skip. A 1 indicates a detected violation. Losses in the delivery example are limited to one dropped frame or ACK. The decision and election controls isolate notification and stable-leader behavior. These models intentionally isolate specific faults and do not reimplement full protocol stacks. The distinct [production control](../integration/handlers/README.md) executes a changed Rust handler in a temporary source copy.

## WP2 · Larger campaigns

Use the same pinned TLC jar and Java settings as above. The following runs take several minutes and allocate temporary build and TLC directories. Use ordinary Python with assertions enabled.

```sh
cargo build --release --features temporal --example finite
export FINITE=target/release/examples/finite
python3 validation/campaign.py 123719 1000000
python3 validation/words_tlc.py 10000
python3 validation/checker_mutants.py
cargo build --features temporal --example commit
python3 validation/mutations.py target/debug/examples/commit > target/commit.csv
diff -u validation/commit.csv target/commit.csv
```

**Independent recurrent-set oracle.** Seed 123719 gave 384,620 holds and 615,380 violations with zero discrepancies across one million generated cases. The generator samples with replacement. These are comparisons, not one million distinct transition systems or separate JVM runs. The oracle uses the twelve templates above. The script preserves the first discrepant JSON record.

**Batched TLC.** Eleven stutter-invariant templates each use 10,000 distinct pairs of seven-bit P and Q masks. One deterministic word visits positions 0 through 6 then loops to 2. Each real step changes position. Weak fairness of Step guarantees progress, so each ID has a fair path and a unique valuation word up to finite stutters. Rust evaluates each input separately. TLC selects an immutable ID at initialization. In a batch where Rust says true, TLC checks the property universally. In a batch where Rust says false, TLC checks its negation universally. Uniqueness up to stutter and existence of a fair run are essential here. Do not apply this grouping argument to branching systems, X or vacuous assumptions. The pending monitor for U/W/R uses the same translation as the small suite.

TLC must exit successfully with its completion message and at least seven distinct states per input across the batch. The 66 batches covered 110,000 input/formula pairs, with 57,347 holds and 52,653 violations, all in agreement. P-only formulas repeat observations when only Q varies. See [counts](word_counts.csv). Two complete runs reproduced the same counts. An additional negative control per template requires a violated goal when both atoms are always true and the positive formula is deliberately negated. A failed ordinary batch preserves its TLA+ source. These results complement the individual branching and action-level TLC runs. They do not prove equivalence.

**Checker mutations.** The script copies the relevant source tree to a temporary directory, verifies the original tests, builds one semantic change at a time offline and requires the designated test to fail. Build failures and timeouts do not count as kills. All 31 were detected. They ignore loops, conflate avoiding histories at joins, merge different obligations at one protocol state, weaken strong fairness in the kernel or the parallel search, discard a valid subcycle on which a strong action is disabled, prune too little, lose entries of a growing table, derive enabledness from any edge, swap operators or operands, redirect edges, pass a cutoff or an interrupted search, erase until acceptance, or accept a nonclosing cycle in either replay. Nine concern the [grouped violations](../docs/temporal/violations.md): they explore past a violation, count steps from bad states, forget consequences, sample one component only, claim absence without the verified checker, call a list complete at the maximum, ignore runs without a key in either rule, or let a run count as settled that moves between known kinds. Five concern [partial graphs](../docs/temporal/partial.md): they let a pass through, forget which states lack steps, read fairness off missing steps, or take the edge of the part for a deadlock or a stutter. Eleven more faults must break [the proofs](../verification/controls.txt).

**Protocol mutations.** In the two-phase commit control, each of 32 reachable source/slot pairs is separately suppressed, replaced by a self-loop or given an inverted message bit. Clean and mutated protocols are checked for valid votes and decisions, stabilization under terminal completion and stabilization with weak service fairness. Rust and TLC agreed on all 291 checks. The [full table](commit.csv) includes all surviving mutations.

| Change | Cases | Safety detected | Raw progress detected | Fair progress detected |
|---|---:|---:|---:|---:|
| Suppress a message | 32 | 0 | 16 | 16 |
| Repeat the current state | 32 | 0 | 32 | 32 |
| Invert the payload | 32 | 32 | 0 | 0 |

The union detected 80 of 96. All 16 survivors remove one ordering choice where two messages can arrive. After the other message arrives the original one is again enabled. The tested properties allow that order. No survivor is counted as a detection. Alongside the 12 earlier hand-written controls this yields 108 model-level mutations, separate from the external handler mutation. TLC consumes the Rust-emitted graph here. It cannot catch a wrong transition omitted by both translations.

The [scale guide](../docs/temporal/scale.md) covers interruption and resource tests. The [Lean guide](../certification/README.md) covers seven invalid certificate controls.

## Branching campaign and independent backends

From the root with the verified TLC_JAR above, run

```sh
cargo build --release --features temporal-disk --example finite
export FINITE=target/release/examples/finite
COMPARE_DISK=1 python3 validation/oracle.py
COMPARE_PARALLEL=4 python3 validation/oracle.py
JOBS=5 python3 validation/branching.py 100000
```

The first two runs each compare serial and alternative engines against 6,912 exhaustive and 10,000 seeded recurrent-subset answers. All agreed. The independent fixed-point formula tests and disk/parallel comparisons cover different populations.

The branching campaign selects mask (7919 j + 237) modulo 2^18 for j starting at 0. Bit 6s+3k+t allows label k from s to t. Start at 0 with silent stutter everywhere. Even j asks F(2), odd j asks GF(2). Label 0 is weakly fair and label 1 is strongly fair. Label-based fairness counts real self-actions. Rust and the subset oracle must agree for each input before TLC runs.

TLC independently decodes the mask with integer arithmetic. For predicted positives it explores every choice with the mask fixed. For predicted negatives it checks the selected observable lasso. It verifies the start, the original edges including closure, WF and SF on that word, and falsity of the original goal. A toggling auxiliary bit and fairness of position advance exclude a permanently frozen witness monitor. This is deliberately asymmetric. Searching for universal failure in a branching graph would reject valid mixed cases. The witness check uses Rust's proposed trace and does not independently discover it.

| Goal | Full positive checks | Negative witness checks |
|---|---:|---:|
| F | 5,133 | 44,867 |
| GF | 10,171 | 39,829 |

All 197 batches passed. See [batch sizes and cumulative counts](branch_counts.csv). This campaign covers a fixed pair of fairness classes, one root and two formulas. The low bit is correlated with the goal because the multiplier is odd. Neither group represents an unbiased random sample. Additional coverage comes from the separate seeded comparisons above.

### Heartbeat timeout and matched query costs

With TLC_JAR set as above, run from the crate root on Linux.

```sh
python3 validation/heartbeat.py
python3 validation/matched.py > target/matched.csv
```

The first command checks the Rust model and runs TLC separately for each combination of timeout (one or two missed slots), connectivity (always connected or eventually connected as a premise) and property (recurrence or stabilization). A slot is a heartbeat, a connected gap or a partition. Adjacent connected gaps are forbidden. The primary stays alive. The backup promotes itself at the threshold and yields on reception. In Rust weak fairness of the whole tick class excludes infinite silent waiting. The TLA+ phase bit changes on every tick so WF also counts repeated heartbeats and repeated partition ticks. Only one-slot stabilization fails in each connectivity regime. The Rust example checks both failing loops by replay and direct formula evaluation. These eight comparisons are separate from the earlier campaigns.

The second command reports six fresh release processes per configuration per size. Compare against [matched.csv](matched.csv). Each starts at zero and uses the same two transitions as temporal_bench. The target is s >= n/2 - 1. Below it both choices strictly increase s without wrapping. Every infinite execution therefore visits the target infinitely often. WF of choice 1 adds a fairness check without changing any verdict. The special row calls fair_eventually (which delegates to eventually without fairness). F and GF use the general product. Times separate graph construction from checking. Peak RSS is the process high-water mark from /proc/self/status, in KiB. Use medians within each configuration. Hardware and system load affect timings.

## The Lasso backend

After `integration/lasso-worker/setup.sh`, build the adapter with the feature and set `COMPARE_LASSO`. Every case is then also decided by [Lasso](../integration/lasso-worker/README.md) in a session of its own graph, and its verdict and counterexample are checked against the serial result. The scripts compare that with the subset oracle as before. An adapter without the feature refuses to run.

```sh
cargo build --release --features temporal-lasso --example finite
export FINITE=target/release/examples/finite COMPARE_LASSO=1
python3 validation/oracle.py                # 6,912 exhaustive and 10,000 seeded cases
python3 validation/campaign.py 123719 2048
python3 validation/lasso_mutants.py DIR     # DIR as used with setup.sh --build
```

On 24 December 2026 all 18,960 cases agreed three ways. The mutation run breaks the bridge in 18 ways, one at a time, and requires the tests in tests/lasso.rs to notice. The first run left two alive. One was a gap: no test had a step predicate that depended on the ends of the step. The other mutant did not do what it claimed. With the test added and the mutant corrected all 18 are killed.
