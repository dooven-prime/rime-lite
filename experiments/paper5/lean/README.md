# Lean 4 companion: RIME Paper V v3.0

Toolchain: Lean `v4.33.0`, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
Matching external caches may be reused; this is not a network-cold Mathlib
rebuild. Do not modify a shared cache.

## Build and audit

```text
lake build Paper5
lake env lean Paper5AxiomAudit.lean
```

## Modules

| Module | Content |
| --- | --- |
| `Paper5.lean` | entry point importing the three modules |
| `Paper5/SupportPartition.lean` | Theorem 3.1 four-class `(R_1, R_2)` partition; Lemma 6.1 image--kernel criterion; Lemma 6.2 rank protection; Theorem 4.1 exact same-support counterexample |
| `Paper5/CenteredBracket.lean` | Proposition 5.1 centered scalar bracket emergence |
| `Paper5/DepthAndCarrierBounds.lean` | Propositions 8.3--8.5 and Witnesses A, B, C |

## Boundary

Not formalized: Proposition 6.3, the numerical `S_4` case study, and the
concrete Rubik ranks. Section 9 uses the exact characteristic-zero replay
in `../exact/characteristic_zero_replay.py`; the three-prime computation
remains a separate regression control. See
[the statement map](../FORMALIZATION_MAP.v3.md) for the full correspondence.
