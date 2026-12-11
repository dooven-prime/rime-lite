# Paper XLIX v1.0 Lean Companion

**Dynamical Dimension Inflation in Circular Fusion Histories**

[Paper DOI](https://doi.org/10.5281/zenodo.25043370) |
[Theorem-to-source map](experiments/paper49/FORMALIZATION_MAP.md) |
[Source manifest](source-manifest.v1.json)

This is the separate code/Lean companion, archive version 1.0. It contains
no paper PDF, manuscript, bibliography or TeX builder. The paper is archived
under the DOI above; the code archive has its own publication identity.

## Contents and Scope

- Ten reusable Mathlib-only geometry modules and five actual circular-model
  adapters, with the complete frozen XLVIII import package.
- Lean 4.33.0, Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`,
  and the same nine external Git revisions in both Lake locks.
- Finite controls for `n=3,4,5`, including all 27, 220 and 2,025 quotient
  states, local updates, reconstruction and signed off-code fixtures.
- Frozen local and GitHub evidence for 51 generic and 24 actual-model
  axiom audits; the allowed transitive axioms are `propext`,
  `Classical.choice`, `Quot.sound`.

The formalization proves the code-point dimension bounds, critical-gap
crossover, fixed-gap static/dynamical comparison and affine readout upper
bound. The continuous-ball extensions, explicit local realization and
matching hybrid affine-margin construction remain paper proofs.

## Reproduction

Use Python 3.13. From the extracted archive root:

```sh
python -O -B replay.py --verify-inputs-only
python -O -B replay.py --controls-only
python -B -m unittest discover -s tests -v
python -O -B replay.py --lake lake
```

The first command checks the complete file set and SHA-256 hashes without
Lean or network access. The second recomputes finite controls. The last
command requires Git, the pinned Lean compiler and the locked external
dependencies; it compiles the upstream inputs, generic library and all five
adapters, then audits all 75 declarations. No repository checkout or
historical Git objects are needed for these commands.

Warnings fail the XLIX generic library and adapters. The unchanged XLVIII
build retains its original warning policy. Matching external dependency
caches may be reused with `--dependency-cache /path/to/.lake/packages`;
on Windows, `--lake` may be an absolute executable path. The replay checks
the external revisions and never substitutes a cached build of the
paper's own libraries for the independent-extraction build.

Generated runtime receipts live under `replay-output/`. Only those two
declared receipt paths, the two Lake cache directories and Python/test cache
directories are exempt from the archive file inventory. Extra source files,
missing inputs and changed bytes fail verification.

## Version Identity

The proof sources and original replay scripts are unchanged from
[candidate commit @SOURCE_COMMIT@](https://github.com/dooven-prime/rime-lite/tree/@SOURCE_COMMIT@/experiments/paper49).
The accepted GitHub run is
[48513775702](https://github.com/dooven-prime/rime-lite/actions/runs/48513775702).
Its original acceptance receipt and Lean replay receipt are included in
`evidence/` and bind the same proof inputs; they are not claims that the
archive-specific wrapper was part of that earlier CI run.

The archive README, replay wrapper, navigation-adjusted formalization map,
tests and manifest are separately hash-bound support files. Original Lake
package names and versions are retained. The source provenance's manuscript
entry records an editorial baseline, not a missing code input. Earlier
receipts retain their accurate pre-publication metadata; this archive's
manifest records the published paper DOI without rewriting those receipts.

The ZIP SHA-256 identifies the complete companion archive. It is distinct
from the paper PDF hash and from the source-manifest hash. The code and
paper can be linked in Zenodo using **Is supplement to** and **Is
supplemented by**, respectively.
