# Paper III: Version 3.0 Reading Copy

- [Active v3.0 manuscript](Paper%20III.md)
- [Version 3.0 reader PDF](paper3_v3_arxiv.pdf)
- [Paper-owned bibliography](references-v3.bib)
- [Lean sources, controls, and reproduction instructions](../../experiments/paper3/README.md)
- [Statement correspondence](../../experiments/paper3/FORMALIZATION_MAP.v3.md)

The reader retains the numbered mathematical results and proofs while
shortening the abstract, revision narrative, and repeated scope discussion.
It makes unitarity and positive route length explicit, gives a direct
neighbor-layer verification of the distance census, and includes the proof
of Proposition 5.1. Formalization inventories and build status are in the
companion, not in the article body. The numbered bibliography contains the
nine cited works.

[Version 2.0](paper3_v2_arxiv.pdf) is the inherited reader with unchanged bytes.
The withdrawn v1 scripts are available in Git history rather than the current
package. No new publication identity or complete Lean acceptance is implied
by the reader build.

```sh
python -B experiments/paper3/validation/build_v3_reader.py
```

The build uses the shared `papers/tex` pipeline and the package-local
`reader-profile.v3.json`, following Papers I and II v3. Its receipt is written
under `output/paper3-v3/reader-build.run.json`, separately from proof evidence.

Candidate CI checks the retained PDF and its inputs, isolated numerical
controls, and a fresh strict four-library Lean build with 63 declaration
audits. Source/PDF validation alone is not full Lean acceptance. The
[companion README](../../experiments/paper3/README.md) documents the boundary.
