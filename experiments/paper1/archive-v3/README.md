# Paper I v3.0 Lean Companion

This source archive accompanies *Spectral Sector Decomposition in the
Rubik's Cube Representation: Exact Canonical Spectrum and a Conditional
Rationality Criterion*. The paper PDF is a separate deliverable and is not
included here. The source companion has no assigned publication DOI at
content freeze.

## Scope

The unchanged proof sources establish the declared four-block spectra,
228-dimensional census, generator-table agreement, and the one-sided
full-group bound `lambda_2 >= 8/9`. The exact correspondence is recorded in
[FORMALIZATION_MAP.v3.md](experiments/paper1/FORMALIZATION_MAP.v3.md).
The conditional compression-trace criteria retain their paper proofs.
Numerical projector residuals and broken-face field recognition are not
promoted to exact results by this archive.

Lean 4.33.0 and the Mathlib revision are fixed in
`experiments/paper1/lean/lean-toolchain` and `lake-manifest.json`.
The source manifest binds all distributed files. No project build outputs
or dependency caches are bundled. The five certificate-generation scripts
are retained as provenance; they are not proof-replay dependencies.

## Reproduction

From the extracted archive root:

```sh
python -O -B experiments/paper1/validation/release_v3.py verify-source
```

Install the declared Lean toolchain with Elan. From
`experiments/paper1/lean/`, run `lake exe cache get` to obtain the locked
external dependencies and available Mathlib cache. Then return to the
extracted root and run:

```sh
python -O -B experiments/paper1/validation/replay_v3_lean.py --lake lake
python -O -B experiments/paper1/validation/release_v3.py verify-source
```

The replay builds this project's sources with warnings as errors and
checks all 48 declared axiom reports. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. Fresh logs and receipts go under `output/`;
the retained `results/lean-replay.v3.json` is never overwritten.
Matching pinned external dependency caches may be reused. This is not a
network-cold reconstruction of Mathlib.

The `source-manifest.v3.json` file preserves the import's original
preparation status and manuscript hashes. They are provenance, not a claim
that paper sources are bundled. The archive's own file-set authority is
`experiments/paper1/companion-manifest.v3.json`.
