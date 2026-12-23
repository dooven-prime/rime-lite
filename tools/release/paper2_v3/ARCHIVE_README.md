# Paper II v3.0 Lean Companion

This source archive accompanies *Noncommutative Transport Topology*. The
paper PDF is a separate deliverable and is not included here. The published
paper record remains PDF-only at
[10.5281/zenodo.25483122](https://doi.org/10.5281/zenodo.25483122).
This companion has no assigned publication DOI at packaging.

## Scope

The unchanged proof sources establish the declared exact QH projectors,
direct transport support, and the two support censuses. The correspondence
is recorded in
[FORMALIZATION_MAP.v3.md](experiments/paper2/FORMALIZATION_MAP.v3.md).
The 24 Lean files comprise eight Paper II files and 16 byte-identical
Paper I v3.0 dependencies. Numerical transport observations and the
separate exact EP algebra check are not members of this Lean archive.

Lean 4.33.0 and the Mathlib revision are fixed in
`experiments/paper2/lean/lean-toolchain` and `lake-manifest.json`.
The companion provenance binds the distributed Lean files and the 81
audit targets. No project build outputs or dependency caches are bundled.
The archive sources are the frozen `paper2-v3.0` bytes.

## Reproduction

From the extracted archive root:

```sh
python -O -B experiments/paper2/validation/replay_companion_v3.py --verify-only
```

Install the declared Lean toolchain with Elan. From
`experiments/paper2/lean/`, run `lake exe cache get` to obtain the locked
external dependencies and available Mathlib cache. Then return to the
extracted root and run:

```sh
python -O -B experiments/paper2/validation/replay_companion_v3.py --lake lake
python -O -B experiments/paper2/validation/replay_companion_v3.py --verify-only
```

The replay builds this project's sources with warnings as errors and
checks all 81 declared axiom reports. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. Fresh logs and receipts go under `output/`;
the retained `results/lean-replay.v3.json` is never overwritten.
Matching pinned external dependency caches may be reused. This is not a
network-cold reconstruction of Mathlib.

The tagged Git files `source-manifest.v3.json`, `validate_sources_v3.py`
and `replay_v3_lean.py` remain the repository checkout replay path. They
are omitted from this archive. The archive's source record is
`experiments/paper2/companion-provenance.v3.json`. The archive's file-set
authority is `experiments/paper2/companion-manifest.v3.json`.
