# Paper XLVIII v1.0

**What Can a Composable Fusion Summary Forget?**

- [Mathematical manuscript](Paper%20XLVIII.md)
- [Reader PDF](paper48_arxiv.pdf)
- [Numbered bibliography](references-v1.bib)
- [Controls, fixed dependencies and reproduction](../../experiments/paper48/README.md)
- [Formalization map](../../experiments/paper48/FORMALIZATION_MAP.md)

This is the first numbered candidate of the history-context algebra paper.
The v1.0 content-freeze tag is `paper48-v1.0`, assigned only after candidate
CI acceptance. It does not identify a Zenodo publication: the paper DOI and
any independently deposited companion are assigned separately. The unnumbered research source is retained
unchanged outside this candidate.

The paper classifies the smallest composable representation of the complete
ordered fusion log. Only rank-one terminal phase can be forgotten. It proves
an exact pairwise two-packet separation formula and the sharp all-rank depth
`floor(5*n/3)-2`, and distinguishes this depth from class count and realization
cost. The rank count and routing inputs retain their Paper XLV ownership.

From this Git checkout:

```sh
python -B experiments/paper48/validation/build_reader.py
python -O -B experiments/paper48/validation/validate_candidate.py
```

The reader uses a fixed revision of the shared numbered-paper TeX builder,
paper-local 22 mm margins, named theorem headings and numbered DOI-linked
references. Its source, bibliography, profile, PDF and evidence inputs are
bound by the paper-owned candidate manifest.
