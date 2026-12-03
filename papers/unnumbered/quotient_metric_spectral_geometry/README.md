# QMSG-1: Kernel Systoles, Spectral Moments, and Lift Costs

[Manuscript](MANUSCRIPT.md) | [Reader PDF](QMSG1-reader-v0.1.pdf) |
[Bibliography](references.bib) |
[Source and controls](../../../experiments/quotient_metric_spectral_geometry/README.md)

Unnumbered mathematical manuscript. This GitHub source snapshot is not a
journal submission or a Zenodo paper deposit. QMSG-1 has no assigned DOI.

The kernel systole gives both the first normalized spectral-moment mismatch
and the sharp near-layer envelope of the second-lift premium. A labelled
coefficient comparison detects the first cost of an alternative lift in a
specified fibre. The finite identities, metric witnesses, even-return
certificate and integer height obstruction have Lean counterparts.
The Dirichlet-GRH character estimate and asymptotic assembly are paper
arguments, not part of the Lean proof closure.

The [theorem map](../../../experiments/quotient_metric_spectral_geometry/companions/qmsg1/FORMALIZATION_MAP.md)
and the dedicated 41-declaration audit are separate from the archived
QMSG-2 and QMSG-3 companions. Their scope is not enlarged by this directory's
placement in the same series.

From this directory, rebuild the reading copy with Pandoc and XeLaTeX:

```sh
pandoc MANUSCRIPT.md -f markdown+tex_math_single_backslash -s -V papersize:a4 -V geometry:margin=23mm -V fontsize:11pt --pdf-engine=xelatex -o QMSG1-reader-v0.1.pdf
```

The manuscript and bibliography are licensed under the repository's
[CC BY 4.0 notice](../../../LICENSE-PAPERS).
