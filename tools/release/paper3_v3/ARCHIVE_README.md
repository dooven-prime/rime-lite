# Paper III v3.0 Lean Companion

This source archive accompanies *Support-Graph Reachability and
Matrix-Composition Obstructions: Image--Kernel Mismatch with a Rubik-Cube
Case Study*. The separately published paper is available at
[10.5281/zenodo.25516456](https://doi.org/10.5281/zenodo.25516456).
No paper files or PDF are included in this software archive. The companion
has no assigned DOI at packaging.

## Scope

The proof sources establish the image--kernel and promotion criteria,
all-length physical-block obstructions, exact Rubik direct support, and
the disjoint-support distance census. The
[formalization map](experiments/paper3/FORMALIZATION_MAP.v3.md) records the
statement-to-declaration correspondence and its mathematical scope.

All 29 Lean files are unchanged bytes from the accepted
[`paper3-v3.0` tag](https://github.com/dooven-prime/rime-lite/tree/paper3-v3.0),
commit `15529e0cd8e848d13dde339bd7bfd032eba37e4d`. They comprise six Paper III
files, 16 published Paper I v3.0 dependencies, and seven published Paper II
v3.0 dependencies. No Paper IV source is required. Lean 4.33.0 and the
Mathlib revision are fixed by the included toolchain and Lake lock.

The archive contains source code, the formalization map, provenance and
file manifests, this README, the MIT license, and the replay script.
Numerical controls, historical preparation inventories, project build
outputs, external dependencies and caches are not bundled.

## Reproduction

From the extracted archive root:

```sh
python -O -B experiments/paper3/validation/replay_companion_v3.py --verify-only
```

Install the declared Lean toolchain with Elan. From
`experiments/paper3/lean/`, run `lake exe cache get` to fetch the locked
external dependencies and available Mathlib cache. Return to the archive
root and run:

```sh
python -O -B experiments/paper3/validation/replay_companion_v3.py --lake lake
python -O -B experiments/paper3/validation/replay_companion_v3.py --verify-only
```

The replay builds local modules serially with warnings as errors, checks
all four library targets, and audits the 63 declared targets. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed. Runtime logs and
receipts go under `output/`, separate from all manifest-bound inputs.
Matching pinned external dependency caches may be reused; this does not
constitute a network-cold reconstruction of Mathlib.

The archive's file-set authority is
`experiments/paper3/companion-manifest.v3.json`; its proof-source identity
is recorded in `experiments/paper3/companion-provenance.v3.json`.
References in the unchanged formalization map to `source-manifest.v3.json`
or historical preparation status refer to the tagged Git checkout, not
to an extra input required by this archive. A successful new replay is
recorded only in its newly generated runtime receipt.
