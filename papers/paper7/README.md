# Paper VII: Version 3.0 Reading Copy

- [Active v3.0 manuscript](Paper%20VII.md)
- [Version 3.0 reader PDF](paper7_v3_arxiv.pdf)
- [Paper-owned bibliography](references-v3.bib)
- [Lean companion, exact certificate, and reproduction instructions](../../experiments/paper7/README.md)
- [Statement correspondence](../../experiments/paper7/FORMALIZATION_MAP.v3.md)

The active Markdown directly replaces the preceding source in this worktree.
It keeps the incidence, rank-protection, and carrier theory, and adds the
exact fixed-frame Rubik $2/9$ classification together with the weighted
corollary. Historical numerical controls, the complete finite family census,
and the certificate summaries are in the companion, rather than the article
body. The numbered bibliography contains the ten works cited in the
manuscript.

[Version 2.1](paper7_v2_1_arxiv.pdf) is the published reader, copied without
changing its bytes. It is not the current reading copy. The published v2.1
DOI remains [10.5281/zenodo.21976516](https://doi.org/10.5281/zenodo.21976516).

The v3.0 reader PDF is published at
[10.5281/zenodo.25708565](https://doi.org/10.5281/zenodo.25708565).
That record deposits the PDF only; no separate Lean archive or release tag
has yet been assigned. Lean sources remain in the repository companion.
Candidate verification and strict CI use
[the paper-local release entry point](../../experiments/paper7/README.md#candidate-and-ci).

```sh
python -B experiments/paper7/validation/build_v3_reader.py
```

A successful reader build does not by itself constitute Lean acceptance.
