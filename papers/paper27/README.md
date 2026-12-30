# Paper XXVII: Entry Sections and Relation-Valued Descent

- [v2.0 manuscript](Paper%20XXVII.md)
- [v2.0 reader PDF](paper27_v2_arxiv.pdf)
- [v2.0 five-cell elimination supplement PDF](paper27_v2_five_cell_supplement.pdf)
- [Supplement source](Five-Cell%20Elimination%20Supplement.md)
- [Published v1.0 reader PDF](paper27_v1_arxiv.pdf)
- [v2.0 bibliography](references-v2.bib)
- [Lean companion](../../experiments/paper27/lean/Paper27.lean)
- [Statement correspondence](../../experiments/paper27/FORMALIZATION_MAP.v2.md)
- [Companion and reproduction instructions](../../experiments/paper27/README.v2.md)

Version 2.0 classifies the designated shortest-exit fiber for all
`n >= 7` and gives a typed handoff on the 35 selected contexts at `n = 7`.
The supplement gives the full five-cell calculations used in Section 6.
Archive the two PDFs together for v2.0. They link to each other at the
`paper27-v2.0` content tag.

For the published v1.0 source and evidence, see the
[paper27-v1.0 tag](https://github.com/dooven-prime/rime-lite/tree/paper27-v1.0)
and [Zenodo record](https://doi.org/10.5281/zenodo.22853891).

Rebuild both PDFs from the repository root:

```sh
python -O -B experiments/paper27/validation/build_v2_reader.py
```
