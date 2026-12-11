# Paper XLV v2.0 Source Companion

**History-Preserving Quadratic Normal Forms for Circular Coalescence:**
*Exact Rank Radii and Near-Extremal Rigidity*.

The version-2 proof entry point is
[FORMALIZATION_MAP.v2.md](experiments/paper45/FORMALIZATION_MAP.v2.md).
The [release notes](experiments/paper45/RELEASE_NOTES.v2.md) summarize the
five mathematical additions. The paper, its source and bibliography are
distributed separately. Their digests are recorded by the companion manifest;
this archive contains no `papers/` directory.

## Reproduction

From the extracted root, using Python 3.13 and the declared Lean toolchain:

```sh
python -O -B experiments/paper45/validation/verify_v2_companion.py
python -O -B experiments/paper45/validation/replay_v2_controls.py
cd experiments/paper45/lean
lake exe cache get
cd ../../..
python -O -B experiments/paper45/validation/replay_v2_lean.py --lake lake
```

Lean 4.33.0 and all nine external Git dependencies are pinned. The replay
builds the local libraries with warnings as errors and checks the exact
484-declaration axiom audit. The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`. Corollaries 10.1 and 10.2 are paper
deductions, not dedicated exported Lean theorems.

Matching external dependency caches may be reused. No compiled project
outputs or external dependency caches are shipped. Using a dependency cache
does not constitute a network-cold rebuild of Mathlib.

Fresh logs and receipts go to `output/paper45-v2/`. A `--receipt` override
inside the extracted root must also remain under `output/`; it cannot
overwrite retained `results/*.v2.json` evidence. Re-run the source verifier
after reproduction to check that the frozen inputs are unchanged.

## Included Controls

The v2 raw-letter BFS independently cross-checks atom updates and verifies
all joint objects at `n=3..6`, rank radii and maximizing objects, the first
three distance layers, near-extremal bounds, and the minimum-log quotient
radius.

The inherited controls are local mirrors under `experiments/paper45/controls/`,
with retained results under `experiments/paper45/results/`. They retain their
v1.0 bytes and ownership, as recorded in
`experiments/paper45/control-provenance.v2.json`. They check 65,992 joint objects across
36 arbitrary-start layouts and the earlier budget and fibre identities.
The replay runs these inherited scripts without optimization, because they
use Python assertions. No inherited source or saved result is rewritten.
All of these controls are finite consistency checks, not all-parameter proofs.

## File and Version Identity

`experiments/paper45/companion-manifest.v2.json` fixes the complete extracted
file set and SHA-256 values. The only permitted extras are root `output/`,
`experiments/paper45/lean/.lake/`, and Python/test cache directories named
`__pycache__` or `.pytest_cache`. The archive contains no PDF or Git checkout.

The manuscript, bibliography and PDF digests are recorded in the manifest;
none of those files is required to verify or rebuild the proofs. The source provenance
records upstream owners separately from warning-cleaned v2 mirrors. The source
verifier checks proof-input hashes against the retained strict replay; the
Lean command above performs a fresh kernel replay.

The snapshot's public archive identity is supplied by its Zenodo record and
repository release anchor, rather than embedded in the proof inputs.
Retained local receipts do not certify a remote CI run. The
[v1.0 paper](https://doi.org/10.5281/zenodo.24187197) remains fixed at
[`paper45-v1.0`](https://github.com/dooven-prime/rime-lite/tree/paper45-v1.0).
The historical `FORMALIZATION_MAP.md` is not the entry point for this archive.
