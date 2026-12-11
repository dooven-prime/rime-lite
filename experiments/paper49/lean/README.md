# Witness Geometry

This is the unchanged finite geometry library and actual-model adapter
source for [Paper XLIX](../../../papers/paper49/Paper%20XLIX.md).
The internal Lake package name and version are retained from the accepted
research inputs; they are not a publication or archive identity.

The default `WitnessGeometry` library has ten reusable Mathlib-only modules:
comparison Fourier analysis, product variance, spectral support rank,
comparison Gram rank, volume packing, critical Gram estimates,
rank-budget embeddings, near-orthogonal codes, branching variance and
near-critical sphere bounds. No circular model is imported by this library.

From this directory:

```sh
lake --no-cache --wfail build WitnessGeometry
lake env lean -DwarningAsError=true Audit.lean
```

The five files under `actual_grid/` connect these tools to actual minimal
complete-log summaries. They use the frozen XLVIII package in
`upstream/paper48/`, not a sibling checkout. Run the complete replay from
the repository or extracted-package root:

```sh
python -B experiments/paper49/validation/replay_lean.py --lake lake
```

The replay checks dependency revisions, builds upstream inputs, compiles
all adapters into fresh temporary outputs and checks 75 axiom audits.
The formalized realization contract is exact on code points. For the
continuous-ball extension and matching affine-margin construction, see
the [formalization map](../FORMALIZATION_MAP.md) and the manuscript.
