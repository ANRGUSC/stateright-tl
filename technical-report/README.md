# Stateright-TL · Temporal verification of executable Rust models

[Read the nine-page report](stateright-tl.pdf) · [LaTeX source](stateright-tl.tex) · [Evaluated revision](https://github.com/ANRGUSC/stateright-tl/tree/608276d91539749f53c6d44307a69eaa96807ebf)

Draft for author review. Build in this directory with pdfLaTeX and TeX Live including Latin Modern, TikZ, microtype and booktabs.

```sh
pdflatex -halt-on-error stateright-tl.tex
pdflatex -halt-on-error stateright-tl.tex
```

The [validation guide](../validation/README.md), [scale experiments](../docs/temporal/scale.md), [handler adapter](../integration/handlers/README.md) and [Lean checks](../certification/README.md) describe how to reproduce the individual experiments. The [ledger](../STATUS.md) tracks limitations and subsequent changes.
