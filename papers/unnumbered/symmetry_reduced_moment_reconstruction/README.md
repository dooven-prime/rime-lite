# QMSG-3: Symmetry-Reduced Moment Reconstruction

[Manuscript](MANUSCRIPT.md) | [Reader PDF](QMSG3-reader-review-v0.1.pdf) |
[Bibliography](references.bib) | [Lean archive on Zenodo](https://doi.org/10.5281/zenodo.24770024) |
[Replay receipt](QMSG3-Lean-companion-v1-REPLAY.md) |
[Source and controls](../../../experiments/quotient_metric_spectral_geometry/README.md)

Unnumbered mathematical manuscript; no journal submission is claimed.
The observations reconstruct unlabelled distributions of count prefixes,
not counts indexed by named endpoints. The mod-three symmetry argument
supplies uniform moment-degree bounds. For fixed weights `8,2,2`, the paper
distinguishes real four-moment reconstruction from rational and integer
three-moment reconstruction. For actual marked word counts, degree three
is sufficient; necessity is not established.

The Lean companion, version 1.0, is publicly archived as
[doi:10.5281/zenodo.24770024](https://doi.org/10.5281/zenodo.24770024).
This DOI identifies the software companion, not a separate paper deposit
or journal publication. The full ZIP is obtained from Zenodo; both receipts
here retain their deposited bytes. The pre-deposit DOI wording in the
frozen receipt is historical. This directory is the GitHub manuscript
entry point; there is no second paper copy under the companion.

The [companion's theorem map](../../../experiments/quotient_metric_spectral_geometry/companions/qmsg3/FORMALIZATION_MAP.md)
specifies the archived 43-input, 78-declaration scope. The GitHub source
view reuses this directory's manuscript and bibliography. Proposition A.2's
rational-point argument and its Corollary 6.2 remain paper proofs outside
Lean; the real four-moment theorem does not substitute for them. Other
paper-only and finite-computation boundaries are listed in that map.

Rebuild the reading copy with:

```sh
pandoc MANUSCRIPT.md -f markdown+tex_math_single_backslash -s -V papersize:a4 -V geometry:margin=23mm -V fontsize:11pt --pdf-engine=xelatex -o QMSG3-reader-review-v0.1.pdf
```

The manuscript is under [CC BY 4.0](../../../LICENSE-PAPERS). The companion
code is MIT, with its included paper source under CC BY 4.0. Expert
correspondence and recipient-specific notes are not included here.
