# Endogenous Spectral Frames and Exact Routed-Incidence Laws

[Manuscript](MANUSCRIPT.md) | [Reader PDF](Incidence-Profiles-reader-v0.1.pdf) |
[Bibliography](references.bib) |
[Exact certificate and replay](../../../experiments/exploratory/structural_functionals/incidence_profiles/README.md)

Unnumbered mathematical note, reader v0.1. [Zenodo v0.1](https://doi.org/10.5281/zenodo.25819269)
archives only the PDF. The [publication anchor](../../../docs/release-anchors/endogenous-incidence-profiles-v0.1.json)
identifies the matching Git source and exact replay.

[Paper VII v3.0](https://doi.org/10.5281/zenodo.25708565) proves the
exact $2/9$ zero-route law when the canonical nine-sector frame is held
fixed. With the same eight quarter turns on axes 0 and 2, the endogenous
seven-sector frame instead has three strictly nested survival sets of
sizes $2$, $12$, and $20$ for perpendicular, opposite, and identical
faces. The uniform zero rate is $17/26$. An irrational entry in the exact
overlap table shows the change is not a refinement.

The replay covers the declared eight-generator family. It is separate from
the [historical exploratory census](https://github.com/dooven-prime/rime-lite/tree/be455ee1453593c63ce8b08cffeaacbb6edb3f1f/experiments/exploratory/structural_functionals/incidence_profiles)
and does not extend Paper VII's theorem or its Lean proof scope.

From this directory, rebuild the reading copy with Pandoc and XeLaTeX:

```sh
pandoc MANUSCRIPT.md -f markdown+tex_math_single_backslash -s -V papersize:a4 -V geometry:margin=23mm -V fontsize:11pt --pdf-engine=xelatex -o Incidence-Profiles-reader-v0.1.pdf
```

The manuscript and bibliography are licensed under the repository's
[CC BY 4.0 notice](../../../LICENSE-PAPERS).
