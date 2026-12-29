# Paper XXII: Version 2.0

- [Active v2.0 manuscript](Paper%20XXII.md)
- [Version 2.0 reader PDF](paper22_v2_arxiv.pdf)
- [Published v2.0 PDF (Zenodo)](https://doi.org/10.5281/zenodo.25751367)
- [Paper-owned bibliography](references-v2.bib)
- [Lean companion, retained computation, and reproduction instructions](../../experiments/paper22/README.md)
- [Statement correspondence](../../experiments/paper22/FORMALIZATION_MAP.v2.md)
- [Publication anchor](../../docs/release-anchors/paper22-v2.0.json)

Version 2.0 gives a direct Fibonacci envelope proof from positive Farey
coordinates and an exact stabilization criterion, with sufficient bound
`p > F_{k+1}`. Section 8 derives the two-term mean deficit from
[Paper XXI v2.0](https://doi.org/10.5281/zenodo.25741798). Section 1.2
records the corrections to version 1.0.

[Version 1.0](paper22_v1_arxiv.pdf) retains the byte-identical published
reader. Its [Zenodo deposit](https://doi.org/10.5281/zenodo.22109140) and
[`paper22-v1.0` source](https://github.com/dooven-prime/rime-lite/tree/paper22-v1.0/papers/paper22)
remain the historical release.

Zenodo archives only the reader PDF. The Lean sources, dependency locks,
and exact controls are fixed at
[`paper22-v2.0`](https://github.com/dooven-prime/rime-lite/tree/paper22-v2.0/experiments/paper22).

```sh
python -B experiments/paper22/validation/build_v2_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v2.json`. Its receipt is written under
`output/paper22-v2/reader-build.run.json`, separately from proof evidence.
