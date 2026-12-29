# Paper XX: Version 2.0 Companion Preparation

This directory provides the proof sources, retained computation, and controls
for the [v2 manuscript](../../papers/paper20/Paper%20XX.md) and
[reading copy](../../papers/paper20/paper20_v2_arxiv.pdf). All reproduction
commands below use files in this repository and the locked external Lean
dependencies.

This remains a review candidate, not a frozen release or publication
assignment. The published v1.0 receipt, computational artifacts, and reader
bytes remain unchanged.

## Candidate and Publication

The [candidate manifest](candidate-manifest.v2.json) binds the reader PDF,
manuscript, bibliography, proof sources, retained computation, historical
v1.0 receipt, and candidate workflow.

```sh
python -O -B experiments/paper20/validation/release_v2.py verify
```

Zenodo publication for this version is **PDF only**. Lean sources and
reproduction instructions stay in this repository; no separate Lean ZIP is
created. The candidate is not itself a DOI or publication assignment.

The workflow replays the retained computational validators and runs the
strict five-library Lean build and 51-target audit. It writes fresh receipts
under `output/paper20-ci/`, distinct from retained local results in
`results/`, and uploads them only after success. CI validates the retained
PDF and build bindings; it does not claim a new Linux PDF build.
Assertion-based maintenance controls run in non-optimized child processes,
even when the candidate gate itself is invoked with `python -O`.

## Reading Copy

```sh
python -B experiments/paper20/validation/build_v2_reader.py
```

The build uses the shared numbered-paper pipeline in `papers/tex/`, with
the paper-local [reader profile](reader-profile.v2.json): 22 mm margins,
numbered `plainurl` references, the retained carrier-survivor figure, and
the scalar/matrix activity comparison. A local page guard keeps the
Appendix A heading and exact witness table together. The reader embeds the vector PDF
when that file is present, and otherwise falls back to the PNG.
It checks the 14 named statements, 13 proof blocks, two figures, reference
resolution, glyphs and box overflow before writing `paper20_v2_arxiv.pdf`.
Generated TeX and logs stay under `output/paper20-v2/reader/`;
`reader-build.run.json` records the exact inputs and output digest
separately from proof evidence.

A successful reader build does not constitute Lean acceptance.

## Mathematical Scope

The paper assumes a declared carrier decomposition preserved by every
transport and sector projector. Its exact Rubik classification concerns
endpoint activity and minimum depths, not an enumeration of all active
generator words. The return argument uses the original representation
operators, not the anti-Hermitian generators of Paper VII.
Paper XXI is not a corollary of the carrier factorization proved here.

## Lean Sources

`lean/` is pinned to Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. It vendors the published Paper I
v3.0, Paper II v3.0, and Paper III v3.0 Lean inputs. The v2 modules prove the
exact Rubik $S_1$-isolation consequences, the 12-pair characterization, the
$81=26+12+43$ partition, all-depth vanishing of the 38 null pairs, one
exact nonzero two-step witness for each of the 14 pairs in $D_2^{\mathrm{act}}$,
and the half-turn return identities that determine every depth profile.

[FORMALIZATION_MAP.v2.md](FORMALIZATION_MAP.v2.md) gives the
statement-to-source correspondence.

Reuse a compatible dependency cache before building:

```sh
python -O -B experiments/paper20/validation/replay_lean.py --lake lake
```

The audit covers 51 declarations and reports only `propext`,
`Classical.choice`, and `Quot.sound`. Matching external caches may be
reused; this is not a network-cold Mathlib rebuild.

## Retained Computation

The computational engine requires a complete orthogonal sectorization. It
stores orthonormal sector bases and multiplies the corresponding rectangular
transport blocks. Endpoint pairs and `source->target` keys use source-first
order. The stored direct-support matrix follows the operator convention
`matrix[target][source] = max_g ||Q_target R_g Q_source||_F`.

The current adapters are:

- `z2_double_regular_engine()`: a 4-dimensional regular-plus-regular Z2 model
  with a pure--hybrid--pure graph path and an exact all-depth carrier
  obstruction;
- `s3_natural_regular_engine()`: a 9-dimensional natural-plus-regular S3
  control model;
- `rubik_engine()`: the canonical 228-dimensional Rubik realization.

| Model | Carrier dimensions | Sectors | Final depth | Support / carrier-path / composition pairs |
|---|---:|---:|---:|---:|
| Z2 regular + regular | 2 + 2 | 3 | 3 | 9 / 7 / 7 |
| S3 natural + regular | 3 + 6 | 6 | 2 | 36 / 28 / 28 |
| Rubik canonical | 64 + 144 + 8 + 12 | 9 | 2 | 53 / 43 / 43 |

Counts are for ordered endpoint pairs and include diagonal pairs when present.
The retained census is computed in `complex128`. For Z2, exactness of the
all-depth conclusion comes from the theorem and its 0/1 construction, not
from treating a floating-point validator PASS as an exact-arithmetic
certificate.

```sh
python experiments/paper20/census.py --model z2 --max-depth 3
python experiments/paper20/census.py --model s3 --max-depth 2
python experiments/paper20/validate_results.py
python experiments/paper20/within_carrier_census.py
python experiments/paper20/validate_within_carrier_census.py
python experiments/paper20/image_kernel_census.py
python experiments/paper20/validate_image_kernel.py
python experiments/paper20/validation/validate_hostile_controls.py
```

The exact within-carrier control uses one carrier, integer
permutation/projector matrices, and a complete depth-two route enumeration.
It retains 24 supported labelled candidates, 16 active products, and eight
exact within-carrier image--kernel obstructions.

The retained v1.0 image--kernel audit remains a bounded numerical record of
the 12 Rubik pairs with overlapping carrier support. The v2 Lean theorems
supply the exact $S_1$ isolation and all-depth vanishing that the v1.0
computational receipt did not claim.

The manuscript figures are presentation-only. The carrier-support diagram
does not consume a scientific result record. The scalar/matrix comparison
recomputes the Paper XIX transition support from the exact transport weights
and plots it against the Paper XX depth profile $|\mathcal R_d|=9,29,43$:

```sh
python figures/paper20/render.py
```

## Historical v1.0 Receipt

The published v1.0 receipt remains the historical computational closure for
that edition. It binds the tagged v1.0 manuscript, declared environment,
implementation, retained results, Rubik source closure, the exhaustive
depth-two image--kernel audit, and hostile regression tests. It does not
represent the v2 Lean theorems.

```sh
python experiments/paper20/validation/validate_release.py
```

Receipt `PASS` establishes the declared historical closure only. It is not a
machine proof of the manuscript, an independent validator of its own
implementation, or an exact-arithmetic certificate for the `complex128`
census.

The README is a downstream navigation and digest index, not an artifact in
the receipt's ordered closure. This permits it to bind the exact receipt
bytes without creating a receipt-to-README-to-receipt cycle.

<!-- paper20-release-receipt-index:start -->
## Exact Release Receipt Index

- Receipt: `experiments/paper20/results/carrier_accessibility_v1.release-receipt.json`
- Exact-file SHA-256: `befaee58cd9d8561faa08ff4de870cb23939d52f2373911a377125940055604b`
- Receipt content SHA-256: `ad746f6ff7626b0e6a3a2b74d08f31bf50be952dfed354dd35c7dbabbb54ba7d`
- Artifact closure SHA-256: `eecca10fe115d9a12be2b250021aa3ba9aba6c82c7124ea9db21fdebc57aee1b`
- Validation mode: `LOCAL_CLOSURE_VERIFICATION`
- Independent validation: `false`
- Receipt included in its own closure: `false`
<!-- paper20-release-receipt-index:end -->
