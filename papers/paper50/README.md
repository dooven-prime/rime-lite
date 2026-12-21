# Paper L: Composable Witness Geometry

*Factorial Left-Action Obstructions and Singular Relaxation of Metric Rigidity*

- [Numbered manuscript](Paper%20L.md)
- [Reading copy](paper50_v1_arxiv.pdf)
- [Paper-owned numbered bibliography](references-v1.bib)
- [Companion entry and reproduction scope](../../experiments/paper50/README.md)
- [Statement-to-source map](../../experiments/paper50/FORMALIZATION_MAP.md)

This unpublished reading copy is based on the unnumbered draft v0.2.
The first editorial pass shortens repeated exposition and moves development
details to the companion. A subsequent mathematical update adds the
zero-slack improvement (4a), doubles the exact exponential constant used in
Section 5, and attains the critical-gap static optimum in (8). The original
perturbative bound and its proof are retained. Three additional Lean modules
cover the refinements, with the declaration correspondence in the companion.
The bibliography cites XLV v2.0; the companion retains the original v1
proof ownership and the recorded lint-only backports. This is a local
prepublication candidate, with no release tag, DOI or publication identity.

Build from the repository root with:

```sh
python -B experiments/paper50/validation/build_reader.py
```

The paper-local profile uses a byte-frozen snapshot of the shared
numbered-paper pipeline. Temporary
TeX and a reader-build receipt are written under `output/paper50-v1/`.
The receipt binds the current manuscript, bibliography, profile, build
sources and PDF without changing proof-source provenance.

The original draft, earlier version, research notes and related-work audit
remain in their original directories. They are not duplicated as parallel
paper sources. Extraction provenance and the exact Lean dependency owners
are recorded in the companion package.

The manuscript PDF and the Lean companion are prepared as separate archival
objects. The companion ZIP excludes the entire `papers/` tree and all
reader-only build materials, while binding the separate PDF's exact SHA-256.
The Markdown, bibliography and reader build remain available in GitHub.
