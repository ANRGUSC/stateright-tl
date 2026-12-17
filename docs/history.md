# Bounded operation histories

Feed one execution to `stateright::history::check(&history)`. The caller supplies
a `History` or deserializes one using `serde_json::from_str::<History>`.
The result is a serializable `Report`. Use `report.verdict` and inspect
`findings` for the first witness of each anomaly. Indices are zero-based
positions in the input, independent of client IDs. A malformed input produces
an error. Search exhaustion yields `Inconclusive` with a reason. The limits are
64 operations per history and 64 item accesses per transaction.

A `Verified` result concerns only the supplied history and the selected checks.
To use the checker inside a finite model, keep the bounded history in the state
key. Otherwise the explorer could merge two prefixes with different histories.
Reject or propagate inconclusive results and malformed inputs. An observation
from one execution cannot certify other paths.

## One register

```json
{"kind":"register","initial":0,"operations":[
  {"client":1,"start":0,"end":3,"op":"write","value":1},
  {"client":2,"start":1,"end":2,"op":"read","value":0}
]}
```

All numbers are unsigned 64-bit integers. Record completed, successful calls.
Use half-open intervals with `start < end`. One client represents one
sequential session. Overlapping calls need distinct clients. If a response is
at or before another invocation, that order must be respected. The overlapping
example admits order `[1,0]`. Moving the read to `[3,4)` violates linearizability.

The search enumerates legal serializations using Stateright's register
specification, merging prefixes with identical completed sets and register
values. It stops after 100,000 distinct configurations. A violation implicates
the whole input, which may contain redundant operations. Pending and
ambiguous outcomes need explicit branching in the calling model. For other
sequential specifications see `semantics::LinearizabilityTester`.

With `"kind":"session"`, supply **version numbers** in `value` and an
initial version in `initial`. Every write must have a distinct version
greater than the initial version. A read returning a version below one
previously read by the same client violates `monotonic-reads`. Falling below
a previous write by that client violates `read-your-writes`. A session can
observe writes from outside the history. This check evaluates per-client
version order only.

## Multi-version item transactions

```json
{"kind":"transactions","operations":[
  {"writes":{"x":1}},
  {"writes":{"y":1}},
  {"reads":{"x":1,"y":0}},
  {"reads":{"x":0,"y":1}}
]}
```

Supply a complete set of transactions. Each reads at most one version per
item before writing at most one version per item. Omitted maps are empty.
Set `"aborted":true` for aborted transactions. Zero is the initial version of
each item. Every other version uniquely identifies a supplied writer of
that item. The harness must know the version order, encoded by increasing
numbers per item. Do not infer order from arbitrary payloads, client IDs or
response times.

The graph contains committed transactions. Its edges connect consecutive
writers (ww), a writer to a reader of its version (wr), and a reader to
the writer of the next committed version (rw). Self edges are excluded.
A read of an aborted version is reported separately. A cycle witness lists
vertices in order with the closing edge implicit.

| Finding | Condition |
| --- | --- |
| G1a | Committed transaction read an aborted write |
| G1c | Cycle using only ww and wr |
| G-single | Cycle using exactly one rw edge |
| G2-item | Cycle using at least one rw edge |
| P4 | Read-modify-write skips an intervening committed version of the same item |
| Long Fork | Two readers see opposite version orderings on two shared items with distinct disjoint writers of the newer versions, as above |

The classes overlap. For example, the input above also exhibits G2-item.
Long Fork reports the four participants in writer, reader, writer, reader
order. This checks a specific two-reader pattern. The checker does not
infer missing versions, intermediate writes, predicate reads or real-time
transaction order. Some isolation levels permit some of these findings.
See [Jepsen's phenomena catalog](https://jepsen.io/consistency/phenomena)
and [Adya's thesis](https://pmg.csail.mit.edu/papers/adya-phd.pdf) for definitions.

Run `cargo test --test history` for anomaly fixtures, boundary cases and
4,096 labeled three-vertex dependency graphs and 5,760 comparisons with the streaming linearizability tester.
