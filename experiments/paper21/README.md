# Paper XXI: Uniform Finite-Field Route Profiles

- [Version 2.0 reading copy](../../papers/paper21/paper21_v2_arxiv.pdf)
- [Published v2.0 reader (Zenodo)](https://doi.org/10.5281/zenodo.25741798)
- [Frozen v2.0 companion sources](https://github.com/dooven-prime/rime-lite/tree/paper21-v2.0/experiments/paper21)
- [Statement correspondence](FORMALIZATION_MAP.v2.md)
- [Lean build and axiom audit](lean/README.md)

Version 2.0 gives a sharp stability criterion for the labelled zero-route
set, a return-word formula for its generic count, and an algebraic generating
function with exact asymptotics. The v2 Lean sources cover the prefix-pole
criterion, stability, the survivor automaton, and the finite return-word
identities. The triangle-tree series, nonrationality, and asymptotics are
proved in the manuscript.

## Exact finite replay

Run from the repository root:

```sh
python -O -B experiments/paper21/validation/validate_generic_series.py
```

The replay compares coefficients from the algebraic series and the rational
projective walk through depth 16, and also checks them by prefix-pole
enumeration through depth 10. It compares the recomputation against
[`generic_series_v2.json`](results/generic_series_v2.json) without changing
the retained result. To inspect a newly generated result, use a scratch path:

```sh
python -B experiments/paper21/generic_series_replay.py --out output/paper21-v2/generic_series.run.json
```

The [v2 CI workflow](../../.github/workflows/paper21-v2-candidate.yml) runs
this exact check, builds the v2 proof sources, and verifies the 38-declaration
axiom audit. It uses the locked Mathlib cache and keeps runner logs separate
from retained results. The reading PDF is built separately.

## Historical release

The [v1.0 source and replay instructions](https://github.com/dooven-prime/rime-lite/tree/paper21-v1.0/experiments/paper21)
and the [published v1.0 PDF](https://doi.org/10.5281/zenodo.22078884) retain
the original release identity. Run the v1 release validator at that tag; it
checks the v1 manuscript and artifact paths, not the active v2 reading copy.

<!-- paper21-release-receipt-index:start -->
## Exact Release Receipt Index

- Receipt: `experiments/paper21/results/route_profiles_v1.release-receipt.json`
- Exact-file SHA-256: `9b4362fa53266de63e51280290a6c992d466c150f78e102975ac4ea6c90c0d49`
- Receipt content SHA-256: `fa9186ee943ba601d723e59a0ef319101cac839b38c9aac02927fb5755942ca4`
- Artifact closure SHA-256: `55fc30e7b12aa34a9fe3078320c3c40617489ca71b86e28473b3ce2d6e5ecbc8`
- Validation mode: `LOCAL_CLOSURE_VERIFICATION`
- Independent validation: `false`
- Receipt included in its own closure: `false`
<!-- paper21-release-receipt-index:end -->
