# Prime Instability Depth and Near-Fibonacci Rigidity in the Positive Farey Tree

[Manuscript](MANUSCRIPT.md) | [Reader PDF](Farey-Bad-Prime-Depth-reader-v0.1.pdf) |
[Bibliography](references.bib) |
[Source and controls](../../../experiments/farey_bad_prime_depth/README.md)

[Zenodo v0.1](https://doi.org/10.5281/zenodo.25798843) archives only the
reader PDF. The [publication anchor](../../../docs/release-anchors/farey-bad-prime-depth-v0.1.json)
binds that PDF to the Git source snapshot, including the finite controls
kept in this repository.

The first instability cutoff for the
defect graph of Paper XXII is a first divisibility depth in the positive
Farey tree. Whole-run growth bounds control sublogarithmic excess windows,
and weighted coordinate moments control fixed relative windows. In
particular, the excess over the Fibonacci lower bound is of logarithmic
order for a density-one set of primes. The minimum for exact denominator
`p` agrees with the first divisibility depth throughout the finite census.

From this directory, rebuild the reading copy with Pandoc and XeLaTeX:

```sh
pandoc MANUSCRIPT.md -f markdown+tex_math_single_backslash -s -V papersize:a4 -V geometry:margin=23mm -V fontsize:11pt --pdf-engine=xelatex -o Farey-Bad-Prime-Depth-reader-v0.1.pdf
```

The manuscript and bibliography are licensed under the repository's
[CC BY 4.0 notice](../../../LICENSE-PAPERS).
