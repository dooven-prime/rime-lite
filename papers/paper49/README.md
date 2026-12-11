# Paper XLIX v1.0

**Dynamical Dimension Inflation in Circular Fusion Histories**

[Mathematical manuscript](Paper%20XLIX.md) |
[Reader PDF](paper49_arxiv.pdf) |
[Bibliography](references-v1.bib) |
[Reproduction package](../../experiments/paper49/README.md) |
[Formalization map](../../experiments/paper49/FORMALIZATION_MAP.md)

This is a local numbered publication candidate, dated 10 December 2026.
No publication DOI, release tag or remote acceptance is assigned by this
package. The unnumbered research source and earlier published proofs are
unchanged.

For the same minimal complete-log quotient and a fixed unit-ball gap
`0 < s < sqrt(2)`, static Euclidean dimension is `Theta_s(n log n)`, whereas
exact nonexpansive right updates require `exp(Theta_s(n))` dimensions.
The paper also gives the critical-gap crossover and a sharp-order affine
log-readout margin. The matching hybrid margin construction remains a
paper proof, distinct from the formalized affine upper bound.

From the repository root, or an independently extracted source package:

```sh
python -B experiments/paper49/validation/build_reader.py
python -O -B experiments/paper49/validation/validate_candidate.py
```

The reader uses a byte-bound copy of the shared numbered-paper builder,
22 mm margins, named theorem headings and numbered DOI-linked references.
Its source, bibliography, profile, builder inputs and PDF are bound by the
candidate manifest. The builder does not require historical Git objects
or another worktree.
