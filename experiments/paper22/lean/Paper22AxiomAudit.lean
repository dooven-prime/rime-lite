import Paper22V2

/-!
# Paper XXII v2.0: Axiom Audit

Prints the exact axioms used by every main declaration across the
Paper XXII v2 Lean modules. Every declaration must depend only on a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

-- Vendored v1.0 baseline (Arithmetic & TypedBridges)
#print axioms Rime.Paper22.continuant_le_fib
#print axioms Rime.Paper22.continuant_fibonacci_envelope
#print axioms Rime.Paper22.bridge_matrices_correct
#print axioms Rime.Paper22.bridge_determinants
#print axioms Rime.Paper22.typedBridgeTableCorrect

-- Module A: PositiveFarey (Lemmas 5.1–5.3 & Theorem 4)
#print axioms Rime.Paper22.positiveRay_gcd
#print axioms Rime.Paper22.positiveRay_le
#print axioms Rime.Paper22.positiveRay_fibonacci_corners
#print axioms Rime.Paper22.positiveRay_coord_bounds
#print axioms Rime.Paper22.positiveRay_fib_corners_attained
#print axioms Rime.Paper22.fib_corner_add
#print axioms Rime.Paper22.positive_bilinear_fib_bound
#print axioms Rime.Paper22.positive_guard_fib_bound
#print axioms Rime.Paper22.positive_NMP_abs_det_bounds
#print axioms Rime.Paper22.positive_NL_ML_abs_det_bounds
#print axioms Rime.Paper22.positiveRay_same_type_abs_det
#print axioms Rime.Paper22.positive_same_type_typed_abs_det
#print axioms Rime.Paper22.positive_PL_abs_det_bound
#print axioms Rime.Paper22.positive_PL_abs_det_bound_all
#print axioms Rime.Paper22.typed_height_bounds
#print axioms Rime.Paper22.positivePath_internal_abs_det
#print axioms Rime.Paper22.positivePath_fib_comb
#print axioms Rime.Paper22.fib_global_witness_identity
#print axioms Rime.Paper22.fib_guard_witness_identity
#print axioms Rime.Paper22.theorem4_height_envelope
#print axioms Rime.Paper22.theorem4_internal_envelope
#print axioms Rime.Paper22.theorem4_global_envelope
#print axioms Rime.Paper22.theorem4_guard_envelope

-- Module B: Stabilization (Section 2.2 & Theorem 5)
#print axioms Rime.Paper22.projAction_injective
#print axioms Rime.Paper22.card_phiStep_bounds
#print axioms Rime.Paper22.isPrimitive_matApply
#print axioms Rime.Paper22.vecToProj_matApply
#print axioms Rime.Paper22.vecToProj_eq_iff_det_zero
#print axioms Rime.Paper22.red_injective_of_det_bound
#print axioms Rime.Paper22.redProj_projAction
#print axioms Rime.Paper22.theorem5_finite_field_stabilization
#print axioms Rime.Paper22.theorem5_layer_equiv

-- Module B2: SharpStabilization (Lemmas 6.1–6.3 and local Theorem 5)
#print axioms Rime.Paper22.redHat_eq_redSet_of_inj
#print axioms Rime.Paper22.hatStep_reduction_commutes
#print axioms Rime.Paper22.redHat_phiStep
#print axioms Rime.Paper22.reachable_hat_eq_suffix_orbit
#print axioms Rime.Paper22.exists_sameLevel_reroot
#print axioms Rime.Paper22.local_injectivity_implies_state_injectivity
#print axioms Rime.Paper22.sharp_local_stabilization_iff
#print axioms Rime.Paper22.localInj_iff_no_dvd
#print axioms Rime.Paper22.internal_fibonacci_stabilization

-- Module C: Catalan (Section 4 & Corollary 3)
#print axioms Rime.Paper22.posPathCount_eq_catalan
#print axioms Rime.Paper22.tripleCatalanConv_eq_sub
#print axioms Rime.Paper22.both_anchor_count_eq_sub
#print axioms Rime.Paper22.corollary3_catalan_enumeration
