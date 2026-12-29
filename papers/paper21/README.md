# Paper XXI: Version 2.0

- [Active v2.0 manuscript](Paper%20XXI.md)
- [Version 2.0 reader PDF](paper21_v2_arxiv.pdf)
- [Published v2.0 PDF (Zenodo)](https://doi.org/10.5281/zenodo.25741798)
- [Paper-owned bibliography](references-v2.bib)
- [Lean companion, retained computation, and reproduction instructions](../../experiments/paper21/README.md)
- [Statement correspondence](../../experiments/paper21/FORMALIZATION_MAP.v2.md)
- [Publication anchor](../../docs/release-anchors/paper21-v2.0.json)

Version 2.0 corrects the routed product to include every intermediate
projector and restores the depth-two path labels `011` and `110`. It gives a
sharp fixed-depth stability criterion and an algebraic characteristic-zero
counting series with a two-term asymptotic and an exponential error rate for
the normalized count. Section 1.2 records the corrections to version 1.0.

[Version 1.0](paper21_v1_arxiv.pdf) retains the published reader. Its
[Zenodo deposit](https://doi.org/10.5281/zenodo.22078884) and
[versioned source](https://github.com/dooven-prime/rime-lite/tree/paper21-v1.0/papers/paper21)
remain the historical release.

Zenodo archives only the reader PDF. The Lean sources, dependency locks,
and computational controls are fixed at
[`paper21-v2.0`](https://github.com/dooven-prime/rime-lite/tree/paper21-v2.0/experiments/paper21).

```sh
python -B experiments/paper21/validation/build_v2_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v2.json`. Its receipt is written under
`output/paper21-v2/reader-build.run.json`, separately from proof evidence.
