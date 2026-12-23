# Paper XIX: Version 1.0 Reading Copy

- [Active v1.0 manuscript](Paper%20XIX.md)
- [Version 1.0 reader PDF](paper19_arxiv.pdf)
- [Paper-owned bibliography](references-v1.bib)
- [Lean sources, exact control, and reproduction instructions](../../experiments/paper19/README.md)
- [Statement correspondence](../../experiments/paper19/FORMALIZATION_MAP.md)

The reader retains the numbered mathematical results and proofs. Declaration
inventories and build status are in the companion, not in the article body.
The numbered bibliography contains the fourteen cited works, in the same
preprint and DOI form used by Papers I–IV.

This is a local reading copy. No publication DOI or release tag is assigned
to this directory. The planned Zenodo deposit is the reader PDF only; Lean
sources remain in the repository companion.

```sh
python -B experiments/paper19/validation/build_v1_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v1.json`. Its receipt is written under
`output/paper19-v1/reader-build.run.json`, separately from proof evidence.
A successful reader build does not by itself constitute Lean acceptance.
