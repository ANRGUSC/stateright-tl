# What a branching-time result establishes

A retrying worker may always have a route to success (`AG EF done`)
even when some execution retries forever (`AF done` fails). A single
successful trace cannot justify the first claim. The two interfaces below
let a reviewer check the obligations at every vertex of the completed graph.

| Question | Evidence | Where to start |
| --- | --- | --- |
| Does a CTL formula hold at the initial states? | Labels for each subformula, discovery ranks and a generated Lean theorem for small instances | [CTL guide](../docs/ctl.md#checking-a-ctl-result-independently) |
| Which states admit a fair path satisfying a nested query? | One positive lasso per satisfying state for each existential subquery, plus a search over the remaining roots | [CTL* guide](../docs/ctl-star.md#checking-nested-queries-through-the-ltl-kernel) |
| Do both logics give the same answer on CTL? | Theorem for a completed graph with no fairness classes, plus a differential test of the Rust embedding | [BranchLink.lean](BranchLink.lean) |

## Proof map

1. [BranchCTL.lean](BranchCTL.lean) defines until by intersection of
   pre-fixed points. `eval_spec` proves bounded iteration exact at every
   state. `checkUntil_sound` and `checkUntil_complete` connect decreasing
   ranks and closure to the least fixed point. Closure checks omissions.
   Completeness here concerns the mathematical rank criterion. The Rust
   format additionally requires ranks below the state count, with zero
   for goals and nonmembers of the least fixed point.
   Decreasing ranks prevent a cycle from justifying itself. The discovery
   invariant applies to abstract insertion histories, regardless of their order.
   The path lemmas establish the interpretation of EU, AU, EG and AG on
   graphs with at least one outgoing edge per vertex.

   [BranchWorklist.lean](BranchWorklist.lean) models the reverse-edge
   stack, per-occurrence predecessor counters and discovery ranks.
   It proves that the stack drains within n pops, the resulting certificate
   passes and the result agrees with bounded iteration.
   [BranchSample.lean](BranchSample.lean) compares the actual ranks and labels
   from the Rust retry example with the executable worklist model.
2. [BranchStar.lean](lean/Proofs/BranchStar.lean) interprets state and
   path formulas separately. A nested quantifier may choose a fresh fair
   continuation from the current vertex. Temporal operators retain the
   current path. `kernel_bit_iff` and `batch_correct` reduce existential
   labels to the translated [Rust kernel](../src/temporal/kernel.rs).
   A conclusive refutation of the negated query establishes one positive
   root. The checker can also accept that root by replay using
   `recorded_positive_sound`. A verified universal answer establishes all
   residual negatives. `flatten_correct` and `label_correct` compose those
   results under the table correspondence conditions.
3. A state with no fair continuation has a false existential label and
   a vacuously true universal label. At the top level, `initial_results`
   and `no_fair_behavior_iff` distinguish a genuine feasible failure from
   a missing initial continuation. If different roots exhibit both,
   the failure wins. If fairness is empty, completion supplies an infinite path.
4. [BranchEmbedding.lean](BranchEmbedding.lean) and
   [BranchLink.lean](BranchLink.lean) relate infinite vertex sequences to
   edge-indexed runs, including parallel edges. `embed_correct` preserves
   CTL truth and `labels_agree` identifies the fixed-point result with a
   conclusive CTL* reduction on the same completed graph.

### From Rust loops to semantic results

Charon and Aeneas translate four additional Rust modules from the crate
into [Kernel.lean](lean/Kernel.lean). CI regenerates the translation and
checks that the host still calls these modules.

* [CTLBridge.rust_correct](CTLBridge.lean) connects the actual
  [until loop](../src/temporal/ctl_step.rs) to the worklist model.
  Given a total graph, its reverse adjacency with multiplicity, word
  bounds, correct initialization and the six storage operations specified
  by `StorageSpec`, a successful run produces the exact until labels and
  valid discovery ranks. A cancelled run satisfies the stop contract.
* [BranchStar.Rust.run_driver](lean/Proofs/StarStep.lean) relates a
  successful [batch](../src/temporal/star_step.rs) to a sequence of
  conclusive queries. The adapter must report emptiness faithfully,
  invoke the specified decision and remove and mark exactly the witnessed
  root on a successful update. A replay must leave no unwitnessed positive
  root in the residual search.
* [SharedStar](lean/Proofs/SharedStar.lean) transfers correctness across
  the [row comparison](../src/temporal/shared_step.rs) at each nesting
  level. `BranchStar.Rust.driver_decide_sound` composes the checked rows
  with [initial selection](lean/Proofs/Roots.lean). Success requires a fair
  continuation and a true label at every root. Failure supplies a feasible
  failing root. Missing fairness is reported only in the absence of such
  a failure.

The [masked fault test](../validation/shared_mutant.py) changes an inner
label while keeping the outer answer true. The audited API must reject it.
This exercises a fault that checking only the final verdict would miss.

### Trust boundary

The CTL theorem in an exported module is about the printed graph, formula,
atom values and roots. Inspect those inputs independently. The Lean evaluator
does not call the Rust worklist. The CTL* theorems assume faithful graph,
formula and fairness tables, valid inputs for replay, a closed domain,
an answering stop callback and the stated conclusive kernel outcomes.
The Rust certificate validator performs the searches and replay. It does
not emit a standalone Lean proof of each CTL* instance.

The [kernel trust assumptions](../docs/temporal/verified.md#what-must-be-trusted)
still apply. The concrete Rust storage and batch adapters must meet their
contracts. Exploration, initialization, predicate evaluation, formula
conversion, cache identity and certificate serialization remain trusted.
The optimized shared product itself has no implementation proof. The
opt-in audit checks its rows before reuse and can be inconclusive.
The proofs concern the translated source, subject to the extraction
toolchain and the stated bounds.

## Reproduce

Run from the repository root with the pinned Lean toolchain and Rust.

```sh
verification/check.sh
sh verification/branch.sh
cargo test --release --features temporal --test ctl_cert --test fair_ctl_star
cargo test --release --features temporal --test fair_ctl_star branching_costs -- --ignored --nocapture
```

The CTL test uses all 512 directed graphs on three vertices, both graph
completions and five queries (5,120 cases). It compares the specialized
worklist and certificate with the shared CTL* search and LTL kernel.
For CTL*, 6,000 seeded cases compare the two label procedures with an
oracle enumerating recurrent edge sets. A separate 512 cases check
certificate round trips. Edited cycles, edge positions, roots, labels,
feasibility flags and missing or extra evidence must be rejected.

## Cost of the second path

[Release run at 49476a5](https://github.com/ANRGUSC/stateright-tl/actions/runs/51638952911/job/159616567603).
The graph is a ring with a self-loop at every vertex. Moving forward is
weakly fair. The query is E G (A F last). Times are medians of five calls
in milliseconds on one hosted Linux runner. Exploration is excluded.
Generation includes equality against the reference certificate. Validation
includes cloning the certificate but excludes JSON parsing.

| States | Shared search | Kernel search | Generate | Validate | JSON bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 0.027 | 0.107 | 0.109 | 0.015 | 1,609 |
| 32 | 0.102 | 0.813 | 0.821 | 0.064 | 17,069 |
| 128 | 0.336 | 8.411 | 9.273 | 0.635 | 247,701 |

Keep the shared product as the default. A dense positive label set requires
many searches and can duplicate long lassos. The benchmark measures one
query family and gives no general speed guarantee.

## Related work

[Isabelle's CTL case study](https://isabelle.in.tum.de/website-Isabelle2017/dist/library/Doc/Tutorial/CTL.html)
and [Doczkal's machine-checked CTL metatheory](https://www.ps.uni-saarland.de/static/doczkal-diss/)
are precedents for mechanized branching-time reasoning.
[Namjoshi](https://kedar-namjoshi.github.io/papers/Namjoshi-CAV-2001.pdf)
develops certifying model checking. [CAVA](https://cava.in.tum.de/) studies
verified executable model checking in Isabelle/HOL.
[starMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC9044404/) addresses
automata-based CTL* checking and the need for results at every state.
The specific question here is how to reuse theorems about a translated
Rust LTL kernel for nested fair queries and independently validate the
specialized CTL implementation's outputs. These comparisons do not establish
a priority claim.
