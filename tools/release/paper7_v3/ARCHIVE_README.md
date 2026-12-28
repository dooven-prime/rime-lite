# Paper VII v3.0 Lean Companion

Lean 4 sources for selected results of *Incidence Geometry of Projected
Operator Composition*, by WuJun Chen.

Paper: [10.5281/zenodo.25708565](https://doi.org/10.5281/zenodo.25708565).
The paper PDF is a separate deposit and is not included here.

## Contents and Scope

This Lean-only package contains 34 local Lean modules: six Paper VII
modules and 28 unchanged published inputs from Papers I--III. It includes
the Lean 4.33.0 toolchain specification, the fully locked external
dependency manifest, a 53-declaration axiom audit, the statement-to-source
map, source provenance, the MIT license, and a standalone verifier/replayer.

The sources establish the image--kernel criterion, rank-protection
identities, dimension/codimension arithmetic, carrier decomposition,
frame covariance and refinement identities, and the exact fixed-frame
Rubik route classification. They include the 63-family and 19-orbit census
and the finite-sum identity for natural-number pair weights.

Geometric dimensions of algebraic varieties, the quantitative
singular-value bounds, and the nonnegative-real-weight extension remain
paper proofs. The package does not claim a Lean formalization of those
statements. See [FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md).

No manuscript, PDF, Python numerical or exact-arithmetic control, internal
coordination note, compiled proof cache, or prior runtime receipt is bundled.

## Verify the Source Files

From the extracted root:

```sh
python -O -B replay_lean.py --verify-only
```

This needs Python 3.12 or later, but no Git checkout, original research
directory, Lean installation, or Python scientific package. It verifies
the complete archive member inventory and all 43 manifest-bound hashes.

## Rebuild the Proofs

Install the toolchain declared in `experiments/paper7/lean/lean-toolchain`.
With that toolchain available:

```sh
cd experiments/paper7/lean
lake exe cache get
cd ../../..
python -O -B replay_lean.py --lake lake
```

Fetching external dependencies requires network access unless matching
dependency checkouts and compiled caches are already available. The
replayer checks every dependency revision and source cleanliness. Mathlib
and its dependencies are not vendored in this ZIP and retain their own
licenses.

The replayer builds all 34 local modules serially, builds the five
libraries with warnings treated as errors, then independently elaborates
the 53-target audit. Only `propext`, `Classical.choice`, and `Quot.sound`
are accepted. Any missing target, diagnostic, unexpected axiom, or source
mutation rejects the replay. These checks remain active under `python -O`.

Fresh receipts and logs go under `output/`; they do not overwrite the
source manifest or any frozen input. Matching external caches may be
reused. A successful replay is not a network-cold Mathlib rebuild or an
independent review of the paper's mathematical interpretation.

## Version Identity

Proof sources are taken byte-for-byte from public Git commit
`be455ee1453593c63ce8b08cffeaacbb6edb3f1f` in the
[RIME Lite repository](https://github.com/dooven-prime/rime-lite/tree/be455ee1453593c63ce8b08cffeaacbb6edb3f1f/experiments/paper7/lean).
[PROVENANCE.json](PROVENANCE.json) records upstream proof owners and the
source paths and hashes. The archive's support documents and verifier are
separately hash-bound; they are not represented as files from that commit.

The software DOI is assigned by the separate software deposit. Its later
publication does not change these frozen source bytes.
