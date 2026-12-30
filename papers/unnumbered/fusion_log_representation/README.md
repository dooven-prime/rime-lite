# Representation-Theoretic Companion to Fusion-Log Enumeration

[Manuscript](MANUSCRIPT.md) | [Reader PDF](Fusion-Log-Representation-reader-v0.1.pdf) |
[Bibliography](references.bib) |
[Finite controls](../../../experiments/fusion_log_representation/README.md) |
[Original companion note](../../../experiments/fusion_log_representation/COMPANION.md)

Unnumbered mathematical companion to [Paper XLV v2.0](https://doi.org/10.5281/zenodo.25091749).
[Zenodo v0.1](https://doi.org/10.5281/zenodo.25800009) archives only the
reader PDF. The [publication anchor](../../../docs/release-anchors/fusion-log-representation-v0.1.json)
identifies the corresponding Git source and finite controls.

Each positive-depth observation module of the endpoint-retaining tower
is a sum of regular modules. Its endpoint character determines the first increment and
the initial Fourier multiplicities. The log-only tower instead uses
the branching of symmetric-group representations.

The cited set-level realization and counting results are covered by the
[XLV v2.0 Lean companion](https://doi.org/10.5281/zenodo.25092527).
The representation-theoretic decompositions are proved in the reading
draft.

From this directory, rebuild with Pandoc and XeLaTeX:

```sh
pandoc MANUSCRIPT.md -f markdown+tex_math_single_backslash -s -V papersize:a4 -V geometry:margin=23mm -V fontsize:11pt --pdf-engine=xelatex -o Fusion-Log-Representation-reader-v0.1.pdf
```

The manuscript and bibliography are licensed under the repository's
[CC BY 4.0 notice](../../../LICENSE-PAPERS).
