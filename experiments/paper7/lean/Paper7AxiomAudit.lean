import Paper7

/-!
# Paper VII v3.0 Full Axiom Audit

Prints the exact axiom dependencies of every main theorem, proposition, corollary,
worked example, and Rubik exact census theorem in `Paper7`.
Every declaration must depend only on a subset of `[propext, Classical.choice, Quot.sound]`.
-/

-- Track A: Abstract incidence geometry theorems
#print axioms Paper7.image_kernel_criterion
#print axioms Paper7.dim_add_codim_I_r
#print axioms Paper7.dim_I_rs_add_relCodim
#print axioms Paper7.square_codim_I_r
#print axioms Paper7.square_codim_min
#print axioms Paper7.square_codim_min_attained
#print axioms Paper7.left_rank_protection_ker
#print axioms Paper7.left_rank_protection
#print axioms Paper7.right_rank_protection_range
#print axioms Paper7.right_rank_protection
#print axioms Paper7.carrier_product_decomposition
#print axioms Paper7.carrier_disjoint_vanishing
#print axioms Paper7.structured_dim_add_codim_r
#print axioms Paper7.structured_dim_add_relCodim_rs
#print axioms Paper7.diagonal_mul_eq_zero_iff
#print axioms Paper7.diagonal_ambient_codim
#print axioms Paper7.pullback_codim_zero_counterexample
#print axioms Paper7.unitary_conjugation_routed_product
#print axioms Paper7.unitary_conjugation_eq_zero_iff
#print axioms Paper7.unitary_conjugation_frobSq
#print axioms Paper7.overlap_row_sum
#print axioms Paper7.overlap_col_sum
#print axioms Paper7.overlap_eq_frobSq
#print axioms Paper7.overlap_nonneg
#print axioms Paper7.overlap_unitary_invariant
#print axioms Paper7.refinement_aggregation
#print axioms Paper7.refinement_all_zero_imp_coarse_zero
#print axioms Paper7.refinement_converse_counterexample
#print axioms Paper7.example1_both_protected
#print axioms Paper7.example2_left_only
#print axioms Paper7.example3_right_only
#print axioms Paper7.example4_unprotected_nonzero
#print axioms Paper7.example5_unprotected_zero

-- Track B: Rubik skew-Hermitian generators, eigenbasis reduction, 576 zeros, 2016 nonzeros, 63 families, 19 orbits
#print axioms Paper7.rho_conjTranspose
#print axioms Paper7.X_halfTurn_eq_zero
#print axioms Paper7.X_inv_eq_neg
#print axioms Paper7.X_blockPreserving
#print axioms Paper7.factor_eq_zero_iff
#print axioms Paper7.routed_product_eq_zero_iff
#print axioms Paper7.cpSkewTbl_eq
#print axioms Paper7.epSkewTbl_eq
#print axioms Paper7.eoSkewTbl_eq
#print axioms Paper7.coSkewTbl_eq
#print axioms Paper7.skew_factor_nonzero_iff
#print axioms Paper7.canonZeroTriple_disjoint
#print axioms Paper7.carrier_zero_of_canonTriple
#print axioms Paper7.rubik_supported_route_zero_iff
#print axioms Paper7.mem_supportedRoutes_spec
#print axioms Paper7.rubik_any_subset_two_ninths
#print axioms Paper7.rubik_18full_two_ninths
#print axioms Paper7.rubik_63_families_census
#print axioms Paper7.rubik_19_orbits_census
#print axioms Paper7.rubik_weighted_two_ninths
