# Paper IV: Version 3.0 Reading Copy

- [Active v3.0 manuscript](Paper%20IV.md)
- [Version 3.0 reader PDF](paper4_v3_arxiv.pdf)
- [Paper-owned bibliography](references-v3.bib)
- [Lean sources, controls, and reproduction instructions](../../experiments/paper4/README.md)
- [Statement correspondence](../../experiments/paper4/FORMALIZATION_MAP.v3.md)

The reader retains the numbered mathematical results and proofs. Declaration
inventories and build status are in the companion, not in the article body.
The numbered bibliography contains the twelve cited works.

[Version 1](paper4_v1_arxiv.pdf), [version 2](paper4_v2_arxiv.pdf) and
[version 2.1](paper4_v2.1_arxiv.pdf) retain their historical reader bytes.
The former unversioned filename is relocated to the v2.1 name. No new
publication identity is implied by the reader build.

```sh
python -B experiments/paper4/validation/build_v3_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v3.json`. Its receipt is written under
`output/paper4-v3/reader-build.run.json`, separately from proof evidence.

Candidate CI checks the retained PDF and its inputs, isolated numerical
controls, and a fresh strict four-library Lean build with 34 declaration
audits. Source/PDF validation alone is not full Lean acceptance. The
[companion README](../../experiments/paper4/README.md) documents the boundary.
