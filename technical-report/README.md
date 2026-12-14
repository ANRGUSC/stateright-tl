# Stateright-TL · Checking progress in executable Rust protocols

[Second edition (PDF)](stateright-tl-second-edition.pdf) · [Standalone LaTeX](stateright-tl-second-edition.tex) · [Maintainer paper](maintainers/stateright-maintainers.pdf)

The 14-page second edition (12 December 2026) opens with a direct comparison against PRs #88–94. It shows why a system that repairs every split can still fail to reach permanent agreement, then demonstrates how to check that stronger property in Rust. It incorporates the direct comparisons with upstream PRs #88 and #94, the review of all 11 proposals, protocol mutations, TLC campaigns, scale measurements and Lean results through [bb11c210](https://github.com/ANRGUSC/stateright-tl/tree/bb11c2105df9bd1645d348ab8d374e4ddd819790). The [heartbeat model](../examples/heartbeat.rs) and [matched query benchmarks](../validation/matched.csv) at [7da37c6b](https://github.com/ANRGUSC/stateright-tl/tree/7da37c6bd7c29b37c3fb2a0392fb7ce6b4ed9469) use the same checker. [Replication instructions](../validation/README.md#heartbeat-timeout-and-matched-query-costs) cover the eight new TLC comparisons and 72 timing runs. See the [comparison scripts and raw results](maintainers/) to reproduce the newer experiments.

Build the second edition with two passes of pdfLaTeX from this directory. Use TeX Live with Latin Modern, TikZ, microtype, booktabs and accsupp. The PDF includes copyable text for the temporal formulas in Sections 09 and 10.

```sh
pdflatex -halt-on-error stateright-tl-second-edition.tex
pdflatex -halt-on-error stateright-tl-second-edition.tex
```

## First edition · Temporal verification of executable Rust models

[Read the nine-page report](stateright-tl.pdf) · [LaTeX source](stateright-tl.tex) · [Evaluated revision](https://github.com/ANRGUSC/stateright-tl/tree/608276d91539749f53c6d44307a69eaa96807ebf)

Draft for author review. Build in this directory with pdfLaTeX and TeX Live including Latin Modern, TikZ, microtype and booktabs.

```sh
pdflatex -halt-on-error stateright-tl.tex
pdflatex -halt-on-error stateright-tl.tex
```

The [validation guide](../validation/README.md), [scale experiments](../docs/temporal/scale.md), [handler adapter](../integration/handlers/README.md) and [Lean checks](../certification/README.md) describe how to reproduce the individual experiments. The [ledger](../STATUS.md) tracks limitations and subsequent changes.
