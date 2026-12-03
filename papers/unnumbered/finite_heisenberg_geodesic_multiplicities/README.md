# QMSG-2: Exact Geodesic Multiplicities in Finite Heisenberg Groups

[Manuscript](MANUSCRIPT.md) | [Reader PDF](QMSG2-reader-review-v0.1.pdf) |
[Lean archive on Zenodo](https://doi.org/10.5281/zenodo.24768146) |
[Replay receipt](QMSG2-Lean-companion-v1-REPLAY.md) |
[Source and controls](../../../experiments/quotient_metric_spectral_geometry/README.md)

Unnumbered mathematical manuscript; no journal submission is claimed.
For each integer modulus `m >= 12`, the paper counts literal shortest words
in the finite Heisenberg group by actual horizontal lifts, letter counts,
integer areas and prescribed suffixes. Its contribution is the finite
stratification and exact enumeration, not a new integer-group geodesic
language or a new four-corner construction.

The source-frozen Lean companion, version 1.0, is publicly archived as
[doi:10.5281/zenodo.24768146](https://doi.org/10.5281/zenodo.24768146).
That DOI identifies software, not a separately deposited paper or journal
publication. The full ZIP is obtained from Zenodo; the receipt here retains
its deposited bytes.

The [companion source view](../../../experiments/quotient_metric_spectral_geometry/companions/qmsg2/README.md)
has 36 hash-bound inputs and an 18-declaration audit. Its historical wording
records the source-freeze stage; current publication metadata is in the
[downstream archive index](../../../docs/release-anchors/qmsg-lean-companions-v1.json).
The paper's monotone-slot product and the companion's last-letter recurrence
are different presentations of the monotone count; the companion does not
certify the Python implementation by refinement.

Rebuild the reading copy with:

```sh
pandoc MANUSCRIPT.md -f markdown+tex_math_single_backslash -s -V papersize:a4 -V geometry:margin=23mm -V fontsize:11pt --pdf-engine=xelatex -o QMSG2-reader-review-v0.1.pdf
```

The manuscript is under [CC BY 4.0](../../../LICENSE-PAPERS); companion code
retains its deposited licensing and scope. Expert correspondence and
recipient-specific reading notes are not part of this public snapshot.
