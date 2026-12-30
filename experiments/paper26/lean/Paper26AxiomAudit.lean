import Paper26V2

/-! Axiom audit for Paper XXVI v2.0. -/

-- TAIII
#print axioms Rime.Paper26.border_sum_le_envelope
#print axioms Rime.Paper26.envelope_mul_sub
#print axioms Rime.Paper26.envelope_eq_closed
#print axioms Rime.Paper26.certificate_envelope
#print axioms Rime.Paper26.certificate_closed_bound
#print axioms Rime.Paper26.taIII_global_bound
#print axioms Rime.Paper26.taIII_pair_bound
#print axioms Rime.Paper26.taIII_chain
#print axioms Rime.Paper26.full_border_attains_envelope
#print axioms Rime.Paper26.taIII_arithmetic_sharp
#print axioms Rime.Paper26.taIII_arithmetic_sharp_closed

-- PFSandwich
#print axioms Rime.Paper26.le_vecMax
#print axioms Rime.Paper26.vecMin_le
#print axioms Rime.Paper26.exists_eq_vecMax
#print axioms Rime.Paper26.exists_eq_vecMin
#print axioms Rime.Paper26.vecMin_pos
#print axioms Rime.Paper26.vecMax_pos
#print axioms Rime.Paper26.absorptionEquation_iff_fundamental
#print axioms Rime.Paper26.ratio_max_bound
#print axioms Rime.Paper26.ratio_min_bound
#print axioms Rime.Paper26.ratio_le_of_solution
#print axioms Rime.Paper26.le_ratio_of_solution
#print axioms Rime.Paper26.homogeneous_ratio_nonpos
#print axioms Rime.Paper26.homogeneous_eq_zero
#print axioms Rime.Paper26.absorptionEquation_unique
#print axioms Rime.Paper26.pf_sandwich_upper
#print axioms Rime.Paper26.pf_sandwich_lower
#print axioms Rime.Paper26.pf_sandwich_pointwise
#print axioms Rime.Paper26.pf_sandwich_lower_uniform
#print axioms Rime.Paper26.pf_sandwich_upper_uniform
#print axioms Rime.Paper26.pf_sandwich_uniform
#print axioms Rime.Paper26.proposition_2_4
#print axioms Rime.Paper26.pf_min_lower
#print axioms Rime.Paper26.pf_min_pos
#print axioms Rime.Paper26.pf_max_min_ratio

-- CernyAlgebra
#print axioms Rime.Paper26.cernyA_of_lt
#print axioms Rime.Paper26.cernyA_last
#print axioms Rime.Paper26.cernyB_of_ne
#print axioms Rime.Paper26.cernyB_last
#print axioms Rime.Paper26.cernyPairEquation_interior
#print axioms Rime.Paper26.cernyPairEquation_boundary
#print axioms Rime.Paper26.cernyPairEquation_last
#print axioms Rime.Paper26.lemma_4_1_interior
#print axioms Rime.Paper26.lemma_4_1_phase_solution
#print axioms Rime.Paper26.cerny_interior_iterate
#print axioms Rime.Paper26.cerny_gap_reduced
#print axioms Rime.Paper26.cerny_boundary_phase
#print axioms Rime.Paper26.lemma_4_1_phase_formula
#print axioms Rime.Paper26.lemma_4_1_le_gap
#print axioms Rime.Paper26.cernyPairSolution_unique_of_reduced
#print axioms Rime.Paper26.ReducedReach.trans
#print axioms Rime.Paper26.reducedReach_last
#print axioms Rime.Paper26.reducedStep_range
#print axioms Rime.Paper26.reducedReach_range
#print axioms Rime.Paper26.homogeneous_step_const
#print axioms Rime.Paper26.homogeneous_reach_const
#print axioms Rime.Paper26.cernyReducedHomogeneous_eq_zero
#print axioms Rime.Paper26.cernyReduced_unique
#print axioms Rime.Paper26.lemma_4_1_unique
#print axioms Rime.Paper26.cernyG_reduced
#print axioms Rime.Paper26.theorem_4_2_pair_solution
#print axioms Rime.Paper26.centralDistance_even
#print axioms Rime.Paper26.centralDistance_odd
#print axioms Rime.Paper26.cernyG_sub
#print axioms Rime.Paper26.cernyG_le_central
#print axioms Rime.Paper26.cernyG_central_eq_gusev
#print axioms Rime.Paper26.theorem_4_2
#print axioms Rime.Paper26.cernyTheta_mul
#print axioms Rime.Paper26.two_n_theta
#print axioms Rime.Paper26.two_n_sub_one_theta
#print axioms Rime.Paper26.cernySine_reflect_left
#print axioms Rime.Paper26.cernySine_reflect_right
#print axioms Rime.Paper26.lemma_4_4_eigen
#print axioms Rime.Paper26.lemma_4_4_perron_vector_pos
#print axioms Rime.Paper26.lemma_4_4_perron_eigenvalue_pos

-- RareRun
#print axioms Rime.Paper26.rareStep_sink
#print axioms Rime.Paper26.rareRun_sink
#print axioms Rime.Paper26.rareRun_append
#print axioms Rime.Paper26.rareStep_le_sink
#print axioms Rime.Paper26.rareRun_le_sink
#print axioms Rime.Paper26.advanceWord_length
#print axioms Rime.Paper26.rareRun_advance
#print axioms Rime.Paper26.rare_advance_resets
#print axioms Rime.Paper26.trailA_nil
#print axioms Rime.Paper26.trailA_append_singleton
#print axioms Rime.Paper26.trailA_suffix
#print axioms Rime.Paper26.trailA_lt_of_not_hasRun
#print axioms Rime.Paper26.not_hasRun_prefix
#print axioms Rime.Paper26.rare_state_eq_trail
#print axioms Rime.Paper26.rare_zero_to_sink_iff
#print axioms Rime.Paper26.rare_run_resets_all
#print axioms Rime.Paper26.theorem_5_1_reset_characterization
#print axioms Rime.Paper26.rare_reset_pair_length
#print axioms Rime.Paper26.theorem_5_1_reset_threshold
#print axioms Rime.Paper26.runMean_equations
#print axioms Rime.Paper26.runMean_zero
#print axioms Rime.Paper26.runEquations_down
#print axioms Rime.Paper26.runEquations_unique
#print axioms Rime.Paper26.theorem_5_1_mean
#print axioms Rime.Paper26.perronPoly_eq_recip
#print axioms Rime.Paper26.recipSum_strictAnti
#print axioms Rime.Paper26.recipSum_two
#print axioms Rime.Paper26.recipSum_one
#print axioms Rime.Paper26.theorem_5_2_n2
#print axioms Rime.Paper26.theorem_5_2_root
#print axioms Rime.Paper26.perronPoly_mul_sub_one
#print axioms Rime.Paper26.theorem_5_2_identity
#print axioms Rime.Paper26.windowFun_eq
#print axioms Rime.Paper26.two_mul_half_pow
#print axioms Rime.Paper26.half_pow_mul_two_pow
#print axioms Rime.Paper26.windowFun_lower
#print axioms Rime.Paper26.windowFun_upper
#print axioms Rime.Paper26.windowFun_strictMono
#print axioms Rime.Paper26.half_pow_lt_inv
#print axioms Rime.Paper26.two_half_pow_lt_inv
#print axioms Rime.Paper26.windowFun_strictAnti
#print axioms Rime.Paper26.windowFun_half
#print axioms Rime.Paper26.theorem_5_2_root_window

-- TAIIICompletion
#print axioms Rime.Paper26.arRun_append
#print axioms Rime.Paper26.arStep_sink
#print axioms Rime.Paper26.arRun_sink
#print axioms Rime.Paper26.arStep_le
#print axioms Rime.Paper26.arRun_le
#print axioms Rime.Paper26.advWord_length
#print axioms Rime.Paper26.arRun_adv
#print axioms Rime.Paper26.adv_resets
#print axioms Rime.Paper26.trailAdv_append_singleton
#print axioms Rime.Paper26.trailAdv_suffix
#print axioms Rime.Paper26.trailAdv_lt_of_not
#print axioms Rime.Paper26.not_hasAdvRun_prefix
#print axioms Rime.Paper26.ar_state_eq_trail
#print axioms Rime.Paper26.ar_zero_to_sink_iff
#print axioms Rime.Paper26.ar_run_resets_all
#print axioms Rime.Paper26.proposition_6_2
#print axioms Rime.Paper26.proposition_6_2_envelope
#print axioms Rime.Paper26.border_pred_imp_constant
#print axioms Rime.Paper26.constant_imp_all_borders
#print axioms Rime.Paper26.proposition_6_3_borders
#print axioms Rime.Paper26.constant_border_sum
#print axioms Rime.Paper26.nonnegative_sum_zero
#print axioms Rime.Paper26.border_sum_eq_envelope_iff
#print axioms Rime.Paper26.proposition_6_3_equality

-- DistanceEnvelope
#print axioms Rime.Paper26.distanceMean_zero
#print axioms Rime.Paper26.distanceMean_depth
#print axioms Rime.Paper26.distanceEnvelope_pos
#print axioms Rime.Paper26.distanceMean_strictMono
#print axioms Rime.Paper26.distanceMean_recurrence
#print axioms Rime.Paper26.distanceWeight_zero
#print axioms Rime.Paper26.distanceWeight_recurrence
#print axioms Rime.Paper26.distanceRecip_eq_weight
#print axioms Rime.Paper26.distanceRecip_strictAnti
#print axioms Rime.Paper26.distancePoly_eq_recip
#print axioms Rime.Paper26.distanceRoot_unique
#print axioms Rime.Paper26.distanceRecip_one
#print axioms Rime.Paper26.geom_inv_sum
#print axioms Rime.Paper26.distanceRecip_alphabet
#print axioms Rime.Paper26.distanceRecip_continuousOn
#print axioms Rime.Paper26.distanceRoot_exists
#print axioms Rime.Paper26.distanceRoot_strictMono_depth
#print axioms Rime.Paper26.survivalCount_zero_absorbed
#print axioms Rime.Paper26.survivalCount_zero_live
#print axioms Rime.Paper26.survivalCount_absorbed
#print axioms Rime.Paper26.survivalCount_succ
#print axioms Rime.Paper26.survivalCount_mono
#print axioms Rime.Paper26.survivalCount_le_depth

-- PairDistance
#print axioms Rime.Paper26.actWord_cons
#print axioms Rime.Paper26.exists_decreasing_letter
#print axioms Rime.Paper26.image_distance_le

-- SpectralEnvelope
#print axioms Rime.Paper26.distanceWeight_pos
#print axioms Rime.Paper26.distanceWeight_le_depth
#print axioms Rime.Paper26.eigenvalue_le_of_positive_vector
#print axioms Rime.Paper26.rareRunPoly_eq_distancePoly

-- EnvelopeEquality
#print axioms Rime.Paper26.not_tightSuccessors_two_absorbing_letters
#print axioms Rime.Paper26.getElem_separator
#print axioms Rime.Paper26.avoidsFactor_append_of_separator
