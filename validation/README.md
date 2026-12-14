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
