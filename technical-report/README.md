# Stateright-TL · Checking progress in executable Rust protocols

[Second edition (PDF)](stateright-tl-second-edition.pdf) · [Standalone LaTeX](stateright-tl-second-edition.tex) · [Maintainer paper](maintainers/stateright-maintainers.pdf)

The 18-page second edition (13 December 2026) opens with a direct comparison against PRs #88–94. It shows why a system that repairs every split can still fail to reach permanent agreement, then demonstrates how to check that stronger property in Rust. It incorporates the direct comparisons with upstream PRs #88 and #94, the review of all 11 proposals, protocol mutations, TLC campaigns, scale measurements and Lean results through [bb11c210](https://github.com/ANRGUSC/stateright-tl/tree/bb11c2105df9bd1645d348ab8d374e4ddd819790). The [heartbeat model](../examples/heartbeat.rs) and [matched query benchmarks](../validation/matched.csv) at [7da37c6b](https://github.com/ANRGUSC/stateright-tl/tree/7da37c6bd7c29b37c3fb2a0392fb7ce6b4ed9469) use the same checker. [Replication instructions](../validation/README.md#heartbeat-timeout-and-matched-query-costs) cover the eight new TLC comparisons and 72 timing runs. See the [comparison scripts and raw results](maintainers/) to reproduce the newer experiments.

Section 12, added on 13 December 2026, reports the [Malachite BFT evaluation](../integration/malachite/): three unmodified Malachite consensus drivers against one Byzantine validator, with the same model run under upstream Stateright 0.31.0 and under a build with ten of its open pull requests merged. That evaluation is partial: 17 of 33 planned configurations have run.

Build the second edition with two passes of pdfLaTeX from this directory. Use TeX Live or MiKTeX with Latin Modern, TikZ, microtype, booktabs and accsupp. The PDF includes copyable text for the temporal formulas in Sections 09 and 10.

```sh
pdflatex -halt-on-error stateright-tl-second-edition.tex
pdflatex -halt-on-error stateright-tl-second-edition.tex
```

The first edition (nine pages, 11 December 2026) was removed from this directory on 13 December 2026. It remains in the repository history at [0379a822](https://github.com/ANRGUSC/stateright-tl/tree/0379a8228b77cc8320efb468ed43b8553ed37edc/technical-report).

The [validation guide](../validation/README.md), [scale experiments](../docs/temporal/scale.md), [handler adapter](../integration/handlers/README.md) and [Lean checks](../certification/README.md) describe how to reproduce the individual experiments. The [ledger](../STATUS.md) tracks limitations and subsequent changes.
