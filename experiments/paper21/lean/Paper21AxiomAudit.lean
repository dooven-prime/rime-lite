import Paper21

/-!
# Paper XXI v2.0 — Kernel Axiom Audit

Prints the exact axioms used by every main definition/theorem/proposition/corollary/example
added in Paper XXI v2.0. Every audited declaration must depend only on a subset of
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).
-/

-- Block 1: Definition 2.1 routed product & Example 2.3
#print axioms Paper21.evalGen_eq_evalGenerator
#print axioms Paper21.supportedPath_iff_step_supported
#print axioms Paper21.routedProduct_apply_basisVec
#print axioms Paper21.routedProduct_eq_zero_iff
#print axioms Paper21.example23_witness

-- Block 2: Theorem 3.1 (Arbitrary-depth prefix-pole criterion)
#print axioms Paper21.theorem3_1_surv_eq_inter
#print axioms Paper21.theorem3_1_forced_nonempty
#print axioms Paper21.theorem3_1_forced_empty

-- Block 3: Section 3.1 (Integral pole vectors) & Proposition 3.2 (Generic profile)
#print axioms Paper21.det_prefixMat
#print axioms Paper21.poleVec_coprime
#print axioms Paper21.poleVec_cast_ne_zero
#print axioms Paper21.evalPrefix_eq_evalMat
#print axioms Paper21.prefixPole_eq_projOfVec
#print axioms Paper21.prefixPole_eq_iff_det_eq_zero
#print axioms Paper21.subword_entry21_eq_neg_poleDet
#print axioms Paper21.consecutive_poles_ne
#print axioms Paper21.card_supportedPaths
#print axioms Paper21.card_supportedRoutes
#print axioms Paper21.proposition3_2_generic_zero_count

-- Block 4: Theorem 4.1 (Fixed-depth stability) & Corollary 4.2 (Monotonicity)
#print axioms Paper21.theorem4_1_stability
#print axioms Paper21.corollary4_2_detSpectrum_mono
#print axioms Paper21.corollary4_2_exclPrimes_mono

-- Optional Block: Proposition 6.1, Corollary 6.2 (matrix powers), Section 7 (Paper XXII link)
#print axioms Paper21.card_survivorState
#print axioms Paper21.proposition6_1_reachable_bound
#print axioms Paper21.proposition6_1_stateSet_eq_image
#print axioms Paper21.proposition6_1_nonzero_iff
#print axioms Paper21.walk_count_eq_vecMul_pow
#print axioms Paper21.corollary6_2_candidate_count
#print axioms Paper21.corollary6_2_nonzero_count
#print axioms Paper21.corollary6_2_zero_count
#print axioms Paper21.section7_defect_update_eq_compl

-- Block 5: Sharp stability, extensions, and the return-word bridge
#print axioms Paper21.exclPrimes_necessary
#print axioms Paper21.sharp_stability
#print axioms Paper21.sharp_stability_of_card_gt_depth
#print axioms Paper21.nontrivial_extension_stability
#print axioms Paper21.sum_distinctRatPoleCount_eq_avoid
#print axioms Paper21.generic_nonzero_count_eq_avoid
#print axioms Paper21.last_return_decomposition
