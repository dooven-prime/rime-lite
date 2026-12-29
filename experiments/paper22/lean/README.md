# Paper XXII Lean Companion

This is the Lean companion for Paper XXII v2.0. The
[arithmetic follow-up](https://github.com/dooven-prime/rime-lite/tree/e765776b96917ff1387ec232c46ba2ff51a75021/experiments/paper22/lean)
was added after the v1 paper release; its original sources and locks are
unchanged here.

The v2 entry point is `Paper22V2.lean`. It re-exports:

- `Paper22.Arithmetic` and `Paper22.TypedBridges`: the inherited continuant
  envelope and Appendix A bridge table;
- `Paper22.PositiveFarey`: positive-ray determinant bounds and the four
  Fibonacci extrema of Theorem 4;
- `Paper22.Stabilization`: labelled defect transitions and the earlier
  guarded stabilization bound `p > F_{2k+1}`;
- `Paper22.SharpStabilization`: unconditional reduction `redHat`,
  commutation with every labelled transition, same-level reroot, and the
  local stabilization equivalence;
- `Paper22.Catalan`: the recurrence and convolution used in Corollary 3.

`Paper22.lean` remains the original arithmetic entry point.

## Scope boundary

The companion does **not** formalize the anchored-Farey geometric
classification, the identification of internal determinants with positive
Farey coordinates, or the finite registry generators. Those claims retain
their manuscript proofs and Python certificates. The Fibonacci corollary
`p > F_{k+1}` is checked under an internal determinant bound on reachable
states. Python witnesses are computational certificates, not Lean theorems.

The [statement map](../FORMALIZATION_MAP.v2.md) gives the declaration
correspondence and identifies the 50 audit targets.

## Reproduction

Run here with Lean 4.33.0 and the locked Mathlib dependency:

```text
lake --file=lakefile.v2.toml --no-cache --wfail build Paper22V2
lake --file=lakefile.v2.toml env lean -j1 -DwarningAsError=true Paper22AxiomAudit.lean
```

The v2 output directory is `.lake/build-v2`. In a new checkout,
`lake --file=lakefile.v2.toml exe cache get` can prepare the pinned Mathlib
cache without changing the paper sources.
