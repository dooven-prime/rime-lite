# Paper XXVI Lean v2.0

This companion extends the partial v1.0 formalization of RIME Paper XXVI.
The unchanged v1.0 module `Formalization/TAIII.lean` is identified by
SHA-256 in [formalization-manifest.v2.json](formalization-manifest.v2.json).

The v1.0 files `Formalization.lean`, `README.md`, and
`formalization-manifest.json` remain the published companion. Version 2.0
adds `Paper26V2.lean` as a separate entry point.

Build and audit from this directory using the v2 profile. It uses the
existing dependency lock and writes its own build outputs.

```text
lake --file=lakefile.v2.toml exe cache get
lake --file=lakefile.v2.toml --no-cache --wfail build Paper26V2
lake --file=lakefile.v2.toml env lean -j1 -DwarningAsError=true Paper26AxiomAudit.lean
```

The project pins Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. `Paper26V2.lean` imports
all nine modules.

## Modules

| Module | Manuscript statements |
| --- | --- |
| `Formalization/TAIII.lean` | Theorem 6.6 border-sum monotonicity, closed envelope, conditional comparison chain; arithmetic sharpness for Proposition 6.8 (v1.0, unchanged) |
| `Formalization/PFSandwich.lean` | Proposition 2.3 absorption equation and uniqueness; Proposition 2.4 PF hitting-time sandwich |
| `Formalization/CernyAlgebra.lean` | Lemma 4.1 phase reduction; Theorem 4.2 quadratic solution and Gusev worst-pair value; Lemma 4.4 base sine eigenpairs |
| `Formalization/RareRun.lean` | Theorem 5.1 linear reset and exponential run mean; Theorem 5.2 division-free polynomial, root selection and root window |
| `Formalization/TAIIICompletion.lean` | Proposition 6.8 advance/reset sharpness; Proposition 6.9 border/constant-word characterization and equality mechanism |
| `Formalization/DistanceEnvelope.lean` | Theorems 6.1--6.3: survival word-count recurrence and monotonicity; distance-reset mean closed form, comparison-vector recurrence, unique positive Perron root, and strict increase of that root in the depth |
| `Formalization/PairDistance.lean` | Theorem 6.1: a shortest merging word supplies a distance-decreasing letter |
| `Formalization/SpectralEnvelope.lean` | Theorem 6.3: positive comparison weights and the Collatz--Wielandt eigenvalue bound; the rare-run polynomial is the two-letter distance polynomial |
| `Formalization/EnvelopeEquality.lean` | Theorem 6.4 and Proposition 6.9: tight successor condition and separator concatenation preserving avoidance of a constant factor |

## Declaration map

| Lean declaration | Role |
| --- | --- |
| `absorptionEquation_iff_fundamental`, `absorptionEquation_unique` | Proposition 2.3, equation form of `(I - Q) h = 1` and uniqueness |
| `pf_sandwich_pointwise`, `pf_sandwich_uniform`, `proposition_2_4`, `pf_max_min_ratio` | Proposition 2.4 |
| `lemma_4_1_interior`, `lemma_4_1_phase_solution`, `lemma_4_1_phase_formula`, `lemma_4_1_unique` | Lemma 4.1 |
| `cernyG_reduced`, `theorem_4_2_pair_solution`, `cernyG_central_eq_gusev`, `theorem_4_2` | Theorem 4.2 |
| `lemma_4_4_eigen`, `lemma_4_4_perron_vector_pos`, `lemma_4_4_perron_eigenvalue_pos` | Lemma 4.4 |
| `theorem_5_1_reset_threshold`, `theorem_5_1_reset_characterization`, `theorem_5_1_mean` | Theorem 5.1 |
| `theorem_5_2_n2`, `theorem_5_2_root`, `theorem_5_2_identity`, `theorem_5_2_root_window` | Theorem 5.2 |
| `distanceMean_recurrence`, `distanceMean_depth`, `distanceEnvelope_pos` | Theorem 6.2 closed means |
| `survivalCount_succ`, `survivalCount_mono`, `survivalCount_le_depth` | Theorem 6.1 word counts |
| `exists_decreasing_letter`, `image_distance_le` | Theorem 6.1 distance decrease |
| `distancePoly_eq_recip`, `distanceRoot_exists`, `distanceRoot_unique`, `distanceRoot_strictMono_depth` | Theorem 6.3 root algebra |
| `distanceWeight_pos`, `distanceWeight_le_depth`, `eigenvalue_le_of_positive_vector` | Theorem 6.3 comparison bound |
| `not_tightSuccessors_two_absorbing_letters` | Theorem 6.4: two absorbing letters are not tight |
| `avoidsFactor_append_of_separator` | Proposition 6.9 separator |
| `proposition_6_2`, `proposition_6_2_envelope` | Proposition 6.8 |
| `proposition_6_3_borders`, `border_sum_eq_envelope_iff`, `proposition_6_3_equality`, `nonnegative_sum_zero` | Proposition 6.9 |

## Boundary

Lean does not construct probability spaces. In particular it does not identify
the absorption solution with expected hitting times, and it does not derive the
Guibas–Odlyzko waiting-time identity. It does not formalize the distance-layer
survival comparison on a general pair chain, nor the lift of the comparison
vector from pair distances to that chain. The finite Collatz–Wielandt
eigenvalue bound is checked. Lean also does not formalize
the block-triangular identification of `rho(Q_{R_n})` with the selected root,
the asymptotic expansions, Lemma 4.3, Lemma 4.5, Theorem 4.6, or the Appendix A
perturbation analysis of Theorem A.1. The sine orthogonality identity of
Lemma 4.4 is not formalized, so the eigenpairs are checked but not shown to
exhaust the spectrum. Proposition 2.3 is formalized through the equation
`(I - Q) h = 1`, not through the matrix inverse.

The audit `../logs/axiom_audit.log` checks 175 theorem and lemma declarations.
Each depends only on a subset of `[propext, Classical.choice, Quot.sound]`.
