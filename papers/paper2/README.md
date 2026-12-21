# Paper II: Version 3.0 Reading Copy

- [Active v3.0 manuscript](Paper%20II.md)
- [Version 3.0 reader PDF](paper2_v3_arxiv.pdf)
- [Paper-owned v3 bibliography](references-v3.bib)
- [Lean companion and numerical controls](../../experiments/paper2/README.md)
- [Imported statement map](../../experiments/paper2/FORMALIZATION_MAP.v3.md)

The active Markdown directly replaces the preceding source in this worktree.
It is edited from the supplied v3.0 draft, retaining the mathematical
statements, exact finite tables, and numerical diagnostics while shortening
the abstract and repeated explanations. Declaration inventories and commands
are in the companion, rather than the article body. The numbered bibliography
contains only the ten works cited in the manuscript.

[Version 2.0](paper2_v2_arxiv.pdf) is the inherited reader, renamed without
changing its bytes. [Version 1.0](paper2_v1_arxiv.pdf) is the historical PDF
supplied separately by the author. Neither is the current reading copy.

There is no frozen v3 candidate, CI result, release tag or new publication
identity yet. The source-intake manifest distinguishes imported material and
historical logs from later verification. Fresh Lean receipts are kept
separately under `output/paper2-v3/`. Reader builds
use the shared `papers/tex` pipeline through the paper-specific profile:

```sh
python -B experiments/paper2/validation/build_v3_reader.py
```

The build receipt is written separately under
`output/paper2-v3/reader-build.run.json`; it is not a Lean acceptance receipt.

The planned Zenodo deposit contains the v3 PDF only. The proof sources,
formalization map and controls remain in the repository rather than a
separate Lean archive. The companion's candidate manifest binds all inputs
and the retained reader without assigning a publication DOI.
