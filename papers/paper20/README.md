# Paper XX: Version 2.0 Reading Copy

- [Active v2.0 manuscript](Paper%20XX.md)
- [Version 2.0 reader PDF](paper20_v2_arxiv.pdf)
- [Paper-owned bibliography](references-v2.bib)
- [Lean companion, retained computation, and reproduction instructions](../../experiments/paper20/README.md)
- [Statement correspondence](../../experiments/paper20/FORMALIZATION_MAP.v2.md)

The active version retains the v1.0 carrier factorization, image--kernel, and survivor-recursion
theory, and adds the exact Rubik $S_1$-isolation theorems, the
$81=9+20+14+38$ finite endpoint-activity census, and the complete depth
profiles $|\mathcal R_d|=9,29,43$. Declaration inventories and
commands are in the companion, rather than the article body. The numbered
bibliography contains the ten works cited in the manuscript.

[Version 1.0](paper20_v1_arxiv.pdf) is the published reader, renamed without
changing its bytes. It is not the current reading copy. The published v1.0
DOI remains [10.5281/zenodo.22076736](https://doi.org/10.5281/zenodo.22076736).

This is a local reading candidate. No publication DOI or release tag is
assigned to this version. The planned Zenodo deposit is the reader PDF only;
Lean sources remain in the repository companion.

```sh
python -B experiments/paper20/validation/build_v2_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v2.json`. Its receipt is written under
`output/paper20-v2/reader-build.run.json`, separately from proof evidence.
A successful reader build does not by itself constitute Lean acceptance.
