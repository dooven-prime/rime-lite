# Paper XXI Lean Formalization

The [statement map](../FORMALIZATION_MAP.v2.md) distinguishes the v2 proofs
from the depth-two and depth-three results proved in v1. The algebraic return
series and its asymptotics are proved in the manuscript.

## Version 2.0

Run in this directory. The project uses Lean 4.33.0 and the Mathlib revision
in the shared `lake-manifest.json` lock. The v2 configuration builds into
`.lake/build-v2`, separate from the v1 build outputs, and treats warnings
as errors in the new `Paper21` library.

```sh
lake --file=lakefile.v2.toml --no-cache build Paper21
lake --file=lakefile.v2.toml env lean -j1 -DwarningAsError=true Paper21AxiomAudit.lean > .lake/build-v2/axiom-audit.run.log
python -O -B ../validation/validate_v2_axioms.py .lake/build-v2/axiom-audit.run.log
```

The validator checks all 38 v2 declarations in order and accepts only
standard Lean axioms. In a clean checkout,
`lake --file=lakefile.v2.toml exe cache get` can prepare the pinned Mathlib
build cache.

## Version 1.0

The original `lakefile.toml`, `FiniteFieldRouteProfiles.lean`, and the
release manifest belong to the
[historical v1 proof package](https://github.com/dooven-prime/rime-lite/tree/paper21-v1.0/experiments/paper21/lean).
Its finite checks include uses of `native_decide`; these are not part of the
38-declaration v2 audit. The imported
`Formalization/UniformModularZeroRouteField.lean` emits inherited lint
warnings; a global `--wfail` therefore rejects the build. The v1 sources
are kept unchanged.
