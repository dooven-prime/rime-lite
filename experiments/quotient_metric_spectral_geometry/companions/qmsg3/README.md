# QMSG-3 companion source view

[Manuscript and reader PDF](../../../../papers/unnumbered/symmetry_reduced_moment_reconstruction/README.md) |
[Theorem map](FORMALIZATION_MAP.md) |
[Full standalone archive](https://doi.org/10.5281/zenodo.24770024)

The repository has one manuscript entry under `papers/unnumbered`.
This deduplicated GitHub view keeps the archived Lean modules, toolchain,
dependency lock, code license and original `qmsg3-proof-freeze.v1.json`.
It is not the complete 43-input standalone archive. The manifest still
identifies all original archive inputs; the public validator checks the
retained proof sources and the shared manuscript/bibliography against it.

This README and the theorem-map navigation are repository metadata, not
replacements for the archive's original hashed documents. The standalone
replay script, its nine regression controls and the archive-only document
context are obtained from the Zenodo ZIP. That deposited package and its
receipts are unchanged.

## Repository replay

Install the toolchain in `lean/lean-toolchain` and acquire its pinned
dependencies/cache with `lake exe cache get` from `lean/`. From the
repository root run:

```sh
python -O -B experiments/quotient_metric_spectral_geometry/validate_public_sources.py --lean-qmsg3
```

Use `--lake PATH` if necessary. This builds both selected audit targets and
compares the 64 plus 14 declaration inventories and their axiom sets with
the original manifest. It does not reconstruct or claim to run the
standalone archive's omitted replay script.

Proposition A.2's rational-point proof and Corollary 6.2 remain outside
the formalized scope. The other paper-only boundaries are in the map.
Code is MIT; the shared manuscript source is CC BY 4.0.
