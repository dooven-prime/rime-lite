# Paper XIX: Version 1.0 Companion Preparation

This directory provides the proof sources and controls for the
[v1 manuscript](../../papers/paper19/Paper%20XIX.md) and
[reading copy](../../papers/paper19/paper19_arxiv.pdf). All reproduction
commands below use files in this repository and the locked external Lean
dependencies.

This remains a review candidate, not a frozen release or publication
assignment.

## Candidate and Publication

The [candidate manifest](candidate-manifest.v1.json) binds the reader PDF,
manuscript, bibliography, proof sources, exact rational control, retained
reader evidence, and candidate workflow.

```sh
python -O -B experiments/paper19/validation/release_v1.py verify
```

Zenodo publication for this version is **PDF only**. Lean sources and
reproduction instructions stay in this repository; no separate Lean ZIP is
created. The candidate is not itself a DOI or publication assignment.

The workflow recomputes the exact rational control and runs the strict
four-library Lean build and 116-target audit. It writes fresh receipts under
`output/paper19-ci/`, distinct from retained local results in `results/`, and
uploads them only after success. CI validates the retained PDF and build
bindings; it does not claim a new Linux PDF build.

## Reading Copy

```sh
python -B experiments/paper19/validation/build_v1_reader.py
```

The build uses the shared numbered-paper pipeline in `papers/tex/`, with
the paper-local [reader profile](reader-profile.v1.json): 11-point body type,
22 mm margins, numbered `plainurl` references and the retained Figure 1.
It checks the 18 named statements, 8 proof blocks, one figure, reference
resolution, glyphs and box overflow before writing `paper19_arxiv.pdf`.
Generated TeX and logs stay under `output/paper19-v1/reader/`;
`reader-build.run.json` records the exact inputs and output digest
separately from proof evidence.

A successful reader build does not constitute Lean acceptance.

## Lean Sources

`lean/` is pinned to Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. It includes the Paper I v3.0
modules and the Paper II v3.0 modules needed for the exact direct
transport graph. Paper III and Paper IV Lean packages are not vendored.

[FORMALIZATION_MAP.md](FORMALIZATION_MAP.md) gives the
statement-to-source correspondence.

Reuse a compatible dependency cache before building:

```sh
python -O -B experiments/paper19/validation/replay_lean.py --lake lake
```

The audit covers 116 declarations and reports only `propext`,
`Classical.choice`, and `Quot.sound`. Matching external caches may be
reused; this is not a network-cold Mathlib rebuild.

## Exact Finite Control

```sh
python -B experiments/paper19/validation/verify_markov.py
python -O -B experiments/paper19/validation/replay_controls.py
```

This control recomputes the exact rational transport matrix, hidden-mass
ratios, edgewise energy derivatives, reversible chain, two-step Gram defect
and maximal-rank minor. It is an independent rational check, not a Lean
declaration.

## Claim Boundary

The generic reversible Markov identity is checked in its rational finite-data
instance. Its real weighted-inner-product formulation is proved in the
manuscript. Exact Rubik weights, collision and energy values, the two-step
Gram defect, and the maximal-rank conclusion are included in the Lean audit.
The three-step block expansion in Section 8 is proved directly in the
manuscript and is not included in that audit.
