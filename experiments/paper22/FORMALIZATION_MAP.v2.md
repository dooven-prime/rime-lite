# Paper XXII v2.0 — Formalization Map

Lean toolchain: `leanprover/lean4:v4.33.0`. Mathlib revision:
`db584cd6d46c92f209a44c0f1c829460d327499d`.
The [v2 build](lean/README.md) and
[`Paper22AxiomAudit.lean`](lean/Paper22AxiomAudit.lean) check 50 declarations
for dependence only on standard Lean axioms.

The continuant and bridge modules are byte-identical to the
[post-v1 arithmetic companion](https://github.com/dooven-prime/rime-lite/tree/e765776b96917ff1387ec232c46ba2ff51a75021/experiments/paper22/lean),
not part of the `paper22-v1.0` archive.

## Claim-by-Claim Mapping

| Paper XXII v2.0 Claim | Status | Verification Artifact / Lean Declaration | Notes / Boundary |
|---|---|---|---|
| Section 2.2: Intrinsic transitions `Φ_{a,K}`, `SL_2(ℤ)` injectivity, deficit monotonicity `|D| ≤ |Φ_{a,K}(D)| ≤ |D|+1` | **Lean 4** | `Paper22.Stabilization`: `projAction_injective`, `card_phiStep_bounds` | Proved uniformly over any field `K` (`ℚ` and `F_q`). |
| Section 2: Definition 2.1, Lemmas 2.2–2.5 (anchor decomposition, two-cusp rigidity, finite orbit slice) | **Prose** | Manuscript Section 2 | Geometric/cyclic-order Farey boundary arguments. |
| Section 3: Theorem 2 & Lemmas 3.1–3.4 (Anchored Farey Classification) | **Prose + Python (`k ≤ 10`)** | Manuscript Section 3; v1.0 `farey_catalan_structure.py` | Planar Farey-tessellation non-crossing arc classification intentionally kept outside Lean. |
| Section 4: Positive path recurrence `P_k = Cat_{k-1}`, triple convolution `[x^{k-2}]Cat(x)^3 = Cat_k - Cat_{k-1}`, **Corollary 3** (`|C_k| = Cat_k + Cat_{k-1}`) | **Lean 4** (algebraic core) + **Prose** (bijection) | `Paper22.Catalan`: `posPathCount_eq_catalan`, `tripleCatalanConv_eq_sub`, `both_anchor_count_eq_sub`, `corollary3_catalan_enumeration` | Recurrence and Catalan convolution identities proved in Lean; bijection with Theorem 2 states is prose. |
| Appendix A: Exact integer bridge table & bilinear determinant identities | **Lean 4** (inherited) | `Paper22.TypedBridges`: `bridge_matrices_correct`, `bridge_determinants`, `typedBridgeTableCorrect` | Post-v1 arithmetic companion. |
| Continuant/Fibonacci all-parameter envelope (v1.0 spine) | **Lean 4** (inherited) | `Paper22.Arithmetic`: `continuant_le_fib`; `Paper22.lean`: `continuant_fibonacci_envelope` | Post-v1 arithmetic companion. |
| **Lemma 5.1**: Positive root coding, primitivity, nesting `V_r ⊆ V_s` | **Lean 4** (recursion) + **Prose** (geometric match) | `Paper22.PositiveFarey`: `PositiveRay`, `positiveRay_gcd`, `positiveRay_le` | Inductive `L/Q` ray generation formalized; geometric identification with `r`-edge Farey path vertices is prose. |
| **Lemma 5.2**: Two-corner Fibonacci domination, corner attainment, four bilinear forms (`F_{r+s}`, `F_{r+s+1}`) | **Lean 4** | `Paper22.PositiveFarey`: `positiveRay_fibonacci_corners`, `positiveRay_fib_corners_attained`, `fib_corner_add`, `positive_bilinear_fib_bound`, `positive_guard_fib_bound`, `positive_NMP_det_bounds`, `positive_NL_ML_det_bounds` | Complete, all-depth. |
| **Lemma 5.3**: Coordinate/height bounds, single-path internal bound `F_r`, all typed determinant rows (same-type `F_{r+s-2}`, distinct `N,M,P` `F_{r+s}`, `P,L` `F_{r+s-1}`, `N,L`/`M,L` `F_{r+s+1}`) | **Lean 4** | `Paper22.PositiveFarey`: `positiveRay_coord_bounds`, `typed_height_bounds`, `positivePath_internal_abs_det`, `positiveRay_same_type_abs_det`, `positive_same_type_typed_abs_det`, `positive_NMP_abs_det_bounds`, `positive_PL_abs_det_bound`, `positive_PL_abs_det_bound_all`, `positive_NL_ML_abs_det_bounds` | Complete, all-depth. |
| **Lemma 5.4**: Typed registry decompositions `U_{≤ k}` and `U_k^{guard}` | **Prose** (geometric identification) + **Lean 4** (registry definitions) | Manuscript Section 5; `InGlobalRegistry`, `InGuardRegistry` in `Paper22.PositiveFarey` | Geometric attach-leaf identification of `U_{≤ k}` and `U_k^{guard}` stays in prose. |
| **Theorem 4**: Unified Fibonacci extrema (`H_k = F_{k+1}`, `M_k^{internal} = F_k`, `M_k^{global} = F_{2k}`, `M_k^{guard} = F_{2k+1}`) | **Lean 4** (arithmetic upper bounds + exact witnesses) | `Paper22.PositiveFarey`: `fib_global_witness_identity`, `fib_guard_witness_identity`, `positivePath_fib_comb`, `theorem4_height_envelope`, `theorem4_internal_envelope`, `theorem4_global_envelope`, `theorem4_guard_envelope` | Proved for all `k ≥ 1` on the typed registries `InGlobalRegistry k` / `InGuardRegistry k` and `PositivePath`. |
| **Lemma 6.1**: Reduction commutes with every labelled transition | **Lean 4** | `Paper22.SharpStabilization`: `hatStep_reduction_commutes`, `redHat_phiStep` | Unconditional; first reduce the hatted projective set, then delete infinity. |
| **Lemma 6.2**: Same-level transport of each cusp to infinity | **Lean 4** | `reachable_hat_eq_suffix_orbit`, `exists_sameLevel_reroot` | Reverse-word transport; no Farey geometry. |
| **Lemma 6.3**: Internal injectivity through deficit `k+1` implies state injectivity through deficit `k` | **Lean 4** | `local_injectivity_implies_state_injectivity` | Uses the same-level reroot. |
| **Lemma 6.4**: Internal determinants equal positive Farey coordinates, and `max I_j = F_j` | **Manuscript proof** + **Python** | Manuscript Section 6; `sharp_stability.py` | Typed denominator comparison stays outside Lean. |
| **Theorem 5**: Exact finite-field stabilization (`G_{≤ k}^{(ℚ)} ≅ G_{≤ k}^{(F_q)}` iff `p ∉ B_k`) | **Lean 4** (local injectivity / internal determinants) + **Manuscript** (Farey coordinates) + **Python** | `sharp_local_stabilization_iff`, `localInj_iff_no_dvd`; `results/sharp_stability_v2.json` | Lean proves the local criterion. The earlier guard theorem `p > F_{2k+1}` remains in `Paper22.Stabilization`. |
| **Corollary 6**: `p > F_{k+1}` implies the labelled graph isomorphism | **Lean 4** under `InternalDetBound (k+1) F_{k+1}` | `internal_fibonacci_stabilization` | The identification of that bound with reachable states remains the manuscript Lemma 6.4. |
| Section 7: Exact finite certificates (`k ≤ 6` low-deficit stability, `k ≤ 10` Farey-Catalan) | **Python** (v1.0 immutable receipts) | `experiments/paper22/{exact_rational_low_deficit.py,farey_catalan_structure.py,results/,validation/}` | Unchanged from v1.0 (DOI: `10.5281/zenodo.22109140`). |
| Section 7: Internal spectra and bad primes through `k = 12`; graph checks through `k = 8` | **Python** | `sharp_stability.py`, `validation/validate_sharp_stability.py` | Finite controls only; not a Lean theorem. |
| Section 8: Mean rational deficit `E|D_w| = N_d^{gen}/3^d - 2` and the rate `5/54` | **Manuscript corollary** | Paper XXI, Proposition 3.2 and Corollary 7.6 | Inherited counting identity; not a Lean theorem. |
