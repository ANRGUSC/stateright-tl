# Adaptive Explicit–Symbolic Model Checking for Rust

When does it pay to switch from enumerating Rust states to asking Z3 for a counterexample? This Stateright-TL experiment compares single-threaded breadth-first search (BFS), incremental SMT, and an automatic mode that gives BFS a 25 ms head start. All three check bounded safety. The core Stateright library is unchanged.

## Three components

| Example | What the check asks | How Z3 gets the transition |
|---|---|---|
| [Malachite vote tally](examples/malachite/) | Does each reported quorum have enough distinct first votes for that value? | A handwritten encoding cross-checked against the pinned Rust tally |
| [TiKV Raft progress](examples/raft/) | Do acknowledgments update the matched index, next index, advance flag and pause state correctly? | Extracted from `maybe_update` and `resume` |
| [smoltcp TCP Reno](examples/tcp-reno/) | Do losses and retransmission timeouts preserve the window, threshold and recovery rules? | Extracted from `on_loss` and `on_rto` |

Raft and Reno share a [source extractor](extraction/) and [native Rust harness](extraction/native.rs). They compile selected upstream methods over reduced structs. The harness supplies the inputs and properties. The checks cover these components within the chosen bounds. They establish no whole-protocol safety or liveness guarantee.

## Key results

> **Correction.** The speedups below compare against BFS models that store the step depth in their state, so BFS explores the
> same states again at every depth. Against a stronger explicit baseline, BFS wins the 12-validator Malachite case by about 90x (using
> symmetry) and the 2,048-input Raft and Reno cases by about 1.5x. SMT wins those two again once Z3 runs inside Rust, and still wins on larger inputs and for proofs without a depth
> bound. See [improvements](improvements/) for corrected numbers and follow-up experiments.

**BFS won on small cases.** At depth six with eight possible inputs per step, BFS took about 2 ms for either Raft or Reno. SMT took 128 ms and 186 ms respectively. Both crossed over between 512 and 1,024 inputs per step. Branching matters even when the graph stays small. At 1,024 inputs Raft reached 6,127 distinct states but evaluated 5,228,544 transitions.

| Component | Size and depth | BFS states | BFS ms | SMT ms | Auto ms | BFS / auto |
|---|---|---:|---:|---:|---:|---:|
| Malachite | 4 validators, 4 deliveries | 185 | 2.24 | 136.51 | 2.98 | 0.75× |
| Malachite | 10 validators, 10 deliveries | 255,869 | 1,118.60 | 194.98 | 232.81 | 4.80× |
| Raft | 2,048 inputs, 6 steps | 12,271 | 1,239.67 | 199.24 | 150.18 | 8.25× |
| TCP Reno | 2,048 inputs, 6 steps | 17,341 | 2,130.77 | 282.53 | 271.05 | 7.86× |

These are [recorded medians](benchmarks/) of three runs per mode on one AMD EPYC 9V74 host. Wall time includes worker startup, solver setup, scheduling and cleanup. It excludes the common parent startup, source download and compilation. Auto may use more CPU because two workers overlap. Independent runs vary, so auto can occasionally measure faster than either standalone median.

**Solver reuse mattered.** In the [separate Malachite scaling study](examples/malachite/SCALING.md), rebuilding at every depth took 1.936 s at ten validators and ten deliveries. Keeping one solver and extending the path took 0.227 s. Incremental SMT first beat BFS on median at nine validators and nine deliveries. At twelve of each, BFS took 18.43 s and incremental SMT took 0.381 s (48.4×). The crossover depends on the workload and machine.

**Instruction counts tell a similar story.** At nine validators and nine deliveries, [Callgrind](examples/malachite/SCALING.md#instruction-counts-near-crossover) counted 2.80 billion guest instructions for BFS and 716 million for incremental SMT. This single instrumented run per method includes startup and Python imports. Hardware counters were unavailable.

**We compared outputs as well as verdicts.** All 4,681 Malachite prefixes through four deliveries matched on six fields. A local two-vote threshold triggered a counterexample that replayed in Rust. Raft and Reno contributed 13,132 prefix comparisons including their negative controls. Larger runs compare verdicts only. These checks provide evidence for the encodings without proving equivalence for every input size.

## Try Raft and Reno

From the repository root on 64-bit Linux with Git, stable Rust and Python 3.10+ installed, run the following in a Python environment.

```sh
python3 -m pip install -r integration/adaptive-smt/extraction/requirements.txt
python3 integration/adaptive-smt/extraction/run.py raft 2048 6
python3 integration/adaptive-smt/extraction/run.py reno 2048 6
python3 integration/adaptive-smt/extraction/verify.py
```

The first run fetches both pinned source revisions. Append `--mode bfs` or `--mode smt` to either example to force a backend. For Malachite, follow the [checkout and one-command test](examples/malachite/README.md). The [scheduler](engine/hybrid.py) reports `BOUNDED_SAFE`, a replayed `VIOLATION`, or `UNKNOWN` if no worker completes conclusively.

## How does explicit exploration connect to Z3?

The common object is the **one-step transition rule**. Given state `s` and
action `a`, Stateright computes a concrete successor. Z3 gets a formula
`T(s, a, s_next)` describing which triples are possible. Both can start
from the initial state independently. Neither requires a fully enumerated
graph as input.

Take the [Malachite tally](examples/malachite/README.md). A concrete
delivery might be validator 2 voting for A. In the [symbolic version](examples/malachite/scale_smt.py),
the validator ID and value are variables. For a unit-weight vote, the
transition is equivalent to the following pseudocode.

```text
bit      = 1 << validator
fresh    = (seen & bit) == 0
seen'    = seen | bit
countA'  = countA + if fresh and value == A then 1 else 0
countB'  = countB + if fresh and value == B then 1 else 0
```

If validator 2 later votes for B, the bit is already set, so neither
counter increases. A separate oracle checks first occurrences directly in
the delivery history. At each depth we ask whether any legal sequence
can produce a quorum with too few distinct first votes. For four equal
validators that means a reported quorum with fewer than three. A satisfying
assignment supplies concrete deliveries for Rust replay. UNSAT rules out
the violation at that depth under the encoding. Small exhaustive output
comparisons provide evidence that the encoding matches Rust.

There are two different ways we combine the engines here.

* **Within a check**, the [Rust examples](engine/main.rs) enumerate finite control
  edges. For example, a lock can move from free to held. The [Z3 driver](engine/hybrid.py)
  keeps the owner and other data symbolic, guarding each update by the
  corresponding control edge. This avoids enumerating every data valuation
  for every control state.
* **Across checks**, automatic mode gives explicit BFS a head start and
  can race it against an independent symbolic check. There is no live
  transfer of the BFS frontier into Z3.

The original tally encoding was handwritten. The [scaling results](examples/malachite/SCALING.md)
compare it with single-threaded BFS in this fork. The [source extraction
experiment](extraction/README.md) derives transitions from selected Raft and
TCP Reno method bodies. The surrounding harness and properties are still
specified by hand. These are bounded component checks.

## Run the shared engine

Use Linux, stable Rust/Cargo, Python 3.10+ and the original pinned Z3 package.
From the repository root:

```sh
python3 -m pip install -r integration/adaptive-smt/examples/malachite/requirements.txt
python3 integration/adaptive-smt/engine/hybrid.py allocation 10 10
python3 integration/adaptive-smt/engine/hybrid.py monitor 8 10 --mode smt
python3 integration/adaptive-smt/engine/hybrid.py lock 4 4 --mutant
```

The last command should exit 1 with an action sequence. Exit 0 means safe
through the requested bound. Exit 2 means inconclusive or invalid arguments.
Use --mode bfs, smt or auto (default), --delay-ms 25 and --budget 30 in seconds.
The driver builds the locked release binary first. The regular models take
N=1..16 and D=1..32. Start small since forcing BFS can consume substantial RAM.

For the real tally and all tests, use the [original checkout instructions](examples/malachite/README.md)
for circlefin/malachite at 0a7347f3a73202336459626563dfef1bdf9546d1, then run:

```sh
python3 integration/adaptive-smt/engine/hybrid.py malachite 10 10 --checkout ../malachite
python3 integration/adaptive-smt/engine/verify.py ../malachite
python3 integration/adaptive-smt/benchmarks/adaptive.py ../malachite
```

The benchmark writes target/adaptive/results.csv. It rotates the order of
the three methods and records every repetition, including CPU costs of
both competitors. Use the original tally runner for its negative fixture.

## How it works

* BFS starts immediately. If it is still running after 25 ms, the driver starts
  an SMT worker. Either engine can finish first. A worker failure or solver
  timeout cannot certify safety. The other worker can still finish within the
  case budget. The parent checks for disagreement when both results are already
  available and terminates and reaps outstanding workers. A winner does not
  require a second verdict. This is an elapsed-time heuristic with a tunable
  head start, without a trained predictor or fixed state-count crossover.
* For the new cases, implement finite control in Case::edges and write the
  data transition and violation predicate once in generic Rust (step and bad).
  The Word trait provides concrete u32 and SMT-LIB interpretations for bitwise
  operations, logical shifts (zero for excessive shifts), wrapping subtraction
  and conditional selection. A symbolic execution of the Rust functions emits
  a relation per reachable control edge. No parsing of arbitrary Rust is needed.
  Adding a model requires binding its finite control and supported operations
  in the Rust adapter. Arbitrary Rust closures, data-dependent control edges,
  heaps and foreign calls cannot be symbolically executed by this prototype.
* The Rust adapter explicitly enumerates the phase graph. At each step Python
  constructs a disjunction for the current reachable phases and action classes,
  retaining the exact source and destination phase guards, symbolic payload,
  registers and transition relation. One Z3 context and solver persist through
  the bound. Each depth, including zero, gets a separate violation query.
  After UNSAT, the proved property can be retained at that depth. An UNKNOWN
  query never contributes an assumed fact. This combines explicit finite
  control and symbolic data inside one check. The scheduler selects between
  complete checks and does not migrate a live BFS frontier into Z3.
* The Malachite adapter uses the [prior handwritten incremental model](examples/malachite/SCALING.md)
  and the actual pinned Rust tally on BFS. It accepts N=4..12, D=1..24.
  A symbolic safety result depends on correspondence of the handwritten
  model to Rust. This experiment adds no proof of that correspondence.
* Each reported violation in the new models is replayed through the native
  transition function. An invalid witness aborts the check. The original
  tally checker treats unexpected violations as errors, so its adapter
  can return UNKNOWN if a worker fails. Its earlier fixture replay is
  separate. The explicit backend inherits Stateright's fingerprint collision
  assumption. Z3 and the runtime interpreters remain trusted.

## Model scope

| Model | N | Property | Local mutation |
|---|---|---|---|
| ack | responders | Every frozen certificate member acknowledged before freeze | Insert an unobserved responder |
| allocation | resources | The two owners' resource masks are disjoint | Second owner ignores first |
| queue | FIFO length | Packed two-bit FIFO head agrees with two reference bit planes | Shift by one bit |
| lock | clients | At most one owner | Admit a second client |
| monitor | FIFO length | Every enqueue emerges at the head after N−1 further shifts | Shift by one bit |
| malachite | validators | Every reported value quorum has sufficient distinct first-vote power | Original fixture tested separately |

The four new component families are small models, not production Raft,
distributed lock or queue implementations. The monitor reuses the FIFO idea.
In monitor, any enqueue can nondeterministically be marked. Phase N stores
its payload, arbitrary later enqueues count down, and phase 1 compares the
head against the saved payload. Every offending window has a path marking
its first enqueue. Only windows finishing within D are checked. D below N
is vacuous. This is a bounded temporal safety monitor, with no fairness,
unbounded liveness or general CTL* acceleration.

Each action ID is class times payload count plus payload, with four payloads
for FIFO models and N otherwise. Classes in order are collect/freeze/hold/reset,
claim A/claim B/release, append/append zero, acquire/contend/release and
append/mark respectively. The control graph restricts enabled classes.
The lock abstracts release as an external event. The original Malachite
action numbering remains unchanged.

## Validation and measurements

[engine/verify.py](engine/verify.py) checks all 4,160 prefixes at N=D=3 across five normal and five
mutated models, including the empty prefix in each tree. For each concrete
action history it requires SAT, then UNSAT for any different phase, data or
violation flag. It also rules out extra symbolic actions after each nonterminal
prefix. Both backends and automatic mode detected all five mutations. The
tests check rejection of a fake witness, exhaustion of the global budget
and BFS completion after an SMT timeout. The previous Malachite differential
evidence is linked above. Larger cases compare verdicts only.

[Raw measurements](benchmarks/adaptive.csv), AMD EPYC 9V74 Linux x86-64,
Rust 1.100.1, Python 3.12.16, Z3 4.15.4. Each row below gives medians
in milliseconds over three runs. Wall time runs from scheduling through
worker cleanup, including SMT setup, excluding compilation and startup of
the common Python parent. CPU is aggregate child user plus system time.
The last column divides BFS wall time by automatic wall time.

| Model | N/D | States | BFS | SMT | Auto | Auto winner | Auto CPU | Speedup |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| ack | 4/4 | 79 | 1.47 | 119.48 | 1.58 | bfs | 1.18 | 0.93x |
| ack | 14/14 | 245,759 | 749.28 | 291.83 | 326.25 | smt | 619.69 | 2.30x |
| allocation | 4/4 | 189 | 2.05 | 133.11 | 2.18 | bfs | 1.42 | 0.94x |
| allocation | 10/10 | 255,879 | 792.01 | 224.64 | 280.10 | smt | 527.23 | 2.83x |
| queue | 3/4 | 149 | 3.83 | 126.21 | 2.95 | bfs | 2.40 | 1.30x |
| queue | 9/11 | 873,813 | 1201.82 | 135.59 | 191.55 | smt | 337.73 | 6.27x |
| lock | 4/4 | 20 | 1.56 | 103.53 | 2.17 | bfs | 1.49 | 0.72x |
| lock | 16/32 | 544 | 3.20 | 521.19 | 3.39 | bfs | 1.86 | 0.94x |
| monitor | 3/4 | 761 | 2.25 | 105.75 | 2.21 | bfs | 1.40 | 1.02x |
| monitor | 8/10 | 2,330,169 | 3537.59 | 150.71 | 185.70 | smt | 330.54 | 19.05x |
| malachite | 4/4 | 185 | 2.24 | 136.51 | 2.98 | bfs | 2.09 | 0.75x |
| malachite | 10/10 | 255,869 | 1118.60 | 194.98 | 232.81 | smt | 436.42 | 4.80x |

The winning backend matched the faster standalone median in all 36 automatic
runs. The lock's small reachable graph still favors BFS even at 16 clients
and 32 steps. The race has real costs, especially extra CPU when both run.
Fixed overhead can outweigh savings on small problems. These are selected
examples on one host, not an estimate of success on unseen protocols. The
timings include no formal certification of the encodings. A policy trained
on held-out workloads and dynamic partitioning of general Rust protocols
remain future work.
