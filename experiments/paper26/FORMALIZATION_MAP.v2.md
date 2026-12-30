# Formalization Map: Paper XXVI v2.0

Lean 4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
Entry point: `experiments/paper26/lean/Paper26V2.lean`. The v1.0 entry point `Formalization.lean` remains unchanged.

## Modules

| Module | Status | Manuscript |
| --- | --- | --- |
| `Formalization/TAIII.lean` | v1.0, vendored unchanged | Theorem 6.6 arithmetic; sharpness arithmetic for Proposition 6.8 |
| `Formalization/PFSandwich.lean` | new | Proposition 2.3, Proposition 2.4 |
| `Formalization/CernyAlgebra.lean` | new | Lemma 4.1, Theorem 4.2, Lemma 4.4 |
| `Formalization/RareRun.lean` | new | Theorem 5.1, Theorem 5.2 |
| `Formalization/TAIIICompletion.lean` | new | Proposition 6.8, Proposition 6.9 |
| `Formalization/DistanceEnvelope.lean` | new | Theorem 6.1, Theorem 6.2, Theorem 6.3 |
| `Formalization/PairDistance.lean` | new | Theorem 6.1 |
| `Formalization/SpectralEnvelope.lean` | new | Theorem 6.3 |
| `Formalization/EnvelopeEquality.lean` | new | Theorem 6.4, Proposition 6.9 |

Vendored SHA-256 of `Formalization/TAIII.lean`:
`82b141cca408a88bfe0f6480a0bd8420e0588ecdc3b68a1fc4c47faf2d7ac7fe`.

## Main declarations

| Statement | Declarations |
| --- | --- |
| Proposition 2.3 | `absorptionEquation_iff_fundamental`, `absorptionEquation_unique` |
| Proposition 2.4 | `pf_sandwich_pointwise`, `pf_sandwich_uniform`, `proposition_2_4`, `pf_max_min_ratio` |
| Lemma 4.1 | `lemma_4_1_phase_formula`, `lemma_4_1_le_gap`, `lemma_4_1_unique` |
| Theorem 4.2 | `cernyG_reduced`, `theorem_4_2_pair_solution`, `cernyG_central_eq_gusev`, `theorem_4_2` |
| Lemma 4.4 | `lemma_4_4_eigen`, `lemma_4_4_perron_vector_pos`, `lemma_4_4_perron_eigenvalue_pos` |
| Theorem 5.1 | `theorem_5_1_reset_threshold`, `theorem_5_1_reset_characterization`, `theorem_5_1_mean` |
| Theorem 5.2 | `theorem_5_2_n2`, `theorem_5_2_root`, `theorem_5_2_identity`, `theorem_5_2_root_window` |
| Theorem 6.1 | `survivalCount_succ`, `survivalCount_mono`, `survivalCount_le_depth`, `exists_decreasing_letter`, `image_distance_le` |
| Theorem 6.2 | `distanceMean_zero`, `distanceMean_depth`, `distanceMean_strictMono`, `distanceMean_recurrence`, `distanceEnvelope_pos` |
| Theorem 6.3 | `distanceWeight_recurrence`, `distancePoly_eq_recip`, `distanceRoot_exists`, `distanceRoot_unique`, `distanceRoot_strictMono_depth`, `distanceWeight_pos`, `distanceWeight_le_depth`, `eigenvalue_le_of_positive_vector` |
| Theorem 6.4 | `not_tightSuccessors_two_absorbing_letters` |
| Proposition 6.9 | `avoidsFactor_append_of_separator` |
| Theorem 6.6 | `border_sum_le_envelope`, `envelope_eq_closed`, `taIII_chain` |
| Proposition 6.8 | `proposition_6_2`, `proposition_6_2_envelope` |
| Proposition 6.9 | `proposition_6_3_borders`, `border_sum_eq_envelope_iff`, `proposition_6_3_equality`, `nonnegative_sum_zero` |

## Scope notes

- Proposition 2.4 is proved from nonnegativity of `Q`, `v > 0`, `rho < 1`,
  `Q v = rho v`, and the absorption equation. Nonnegativity of `h` is not
  assumed. The hypothesis `0 <= rho` is not needed. The displayed bounds are
  `1/(1-rho) <= max h <= (v_max/v_min)/(1-rho)`.
- Proposition 2.3 is the equation `(I - Q) h = 1` in coordinates, plus
  uniqueness. The Neumann series and the matrix inverse are not constructed.
- Theorem 4.2 verifies the explicit quadratic and evaluates its maximum. The
  identification of that maximum with `H_2(C_n)` uses Lemma 4.1, which is
  formalized, together with the modelling identification of the linear system
  with expectations.
- Lemma 4.4 checks the eigen-equation and positivity. Sine orthogonality, and
  hence that the sine vectors form a basis, is not formalized.
- Theorem 5.1 formalizes the automaton, the reset threshold, the run
  characterization, and the unique solution of the run equations. The
  identification of those equations with expectations is external.
- Theorem 5.2 formalizes the polynomial, root selection, the spectral
  identity, and the window. The block-triangular reduction that identifies
  `rho_n` with that root, and the expansion `2^(-n)(1+O(n 2^(-n)))`, stay
  in the manuscript.
- Theorem 6.1 formalizes the extremal survival word-count recurrence and the
  existence of a distance-decreasing letter. The induction comparing a
  general pair chain with that process stays in the manuscript.
- Theorems 6.2 and 6.3 formalize the extremal mean recurrence, the closed
  form, the reciprocal Perron equation, existence and uniqueness of the
  positive root, and strict increase of that root in the depth. The finite
  Collatz–Wielandt eigenvalue bound is formalized. The lift of the
  comparison vector from pair distances to a general pair chain stays in the
  manuscript.
- Proposition 6.8 formalizes the automaton combinatorics. The classical
  run-waiting expectation is represented by the envelope identity of the
  complete border set.
- Theorem 6.4 records the tight successor predicate: exactly one letter
  decreases the distance by one, and every other letter restores distance
  `D`. The two-absorbing-letter configuration is rejected. The common
  equality theorem itself stays in the manuscript.
- Proposition 6.9 formalizes the border characterization and the algebraic
  equality mechanism on finite sums. Almost-sure equality on a probability
  space is not constructed.

## Explicit noncoverage

- Probability spaces and expected hitting times.
- The distance-layer survival comparison on a general pair chain, and the
  lift of the comparison vector to that chain.
- The Guibas–Odlyzko waiting-time identity.
- Lemma 4.3, Lemma 4.5, Theorem 4.6 and Theorem A.1, including the Appendix A
  perturbation analysis.
- Asymptotic expansions and gap–mean limits.
- Common-stream coupling in Theorem 6.6.

## Audit

The v2.0 axiom audit lists 175 theorem and lemma declarations.
Each depends only on a subset of `[propext, Classical.choice, Quot.sound]`.
The sources contain no `sorry`, `admit`, `native_decide`, or custom axiom.
