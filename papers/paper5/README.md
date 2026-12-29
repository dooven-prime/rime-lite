# Paper V: Version 3.0 Reading Copy

- [Active v3.0 manuscript](Paper%20V.md)
- [Version 3.0 reader PDF](paper5_v3_arxiv.pdf)
- [Paper-owned bibliography](references-v3.bib)
- [Lean companion, exact rank checks, and reproduction instructions](../../experiments/paper5/README.md)
- [Statement correspondence](../../experiments/paper5/FORMALIZATION_MAP.v3.md)

The active version retains the Boolean support, cancellation, and incidence
theory, and adds the three-layer depth hierarchy and characteristic-zero
Rubik saturation results. The routed image algebra has dimension 379 and
saturates at depth 3; the adjoint Lie algebra has dimension 122 and closes
at depth 6. The three-prime computation remains a separate regression control.
Declaration inventories and commands are in the companion, rather than the
article body. The numbered bibliography contains the thirteen works cited in
the manuscript.

[Version 2.0](paper5_v2_arxiv.pdf) is the published reader, copied without
changing its bytes. The published v2.0 DOI remains
[10.5281/zenodo.21634007](https://doi.org/10.5281/zenodo.21634007).

This is a local reading candidate. No publication DOI or release tag is
assigned to this version. The planned Zenodo deposit is the reader PDF only;
Lean sources remain in the repository companion. The candidate manifest
binds this PDF to its source, bibliography, figures, exact rank inputs,
and formalization map. No separate Lean ZIP is required for this release.

```sh
python -B experiments/paper5/validation/build_v3_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v3.json`. Its receipt is written under
`output/paper5-v3/reader-build.run.json`, separately from proof evidence.
A successful reader build does not by itself constitute Lean acceptance.
