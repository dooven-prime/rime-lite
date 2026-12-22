import Paper4

/-! Axiom audit for the Paper IV v3.0 Lean companion. -/

-- R1: published Paper II interface
#print axioms Paper2.rho_conjTranspose
#print axioms Paper2.QT_isHermitian
#print axioms Paper2.HT_isHermitian
#print axioms Paper2.QT_HT_commute
#print axioms Paper2.R1_hermitian_commuting
-- R2: published Paper II interface
#print axioms Paper2.finrank_E
#print axioms Paper2.E_orthogonal
#print axioms Paper2.E_iSupIndep
#print axioms Paper2.E_iSup_eq_top
#print axioms Paper2.E_isInternal
#print axioms Paper2.jointSpace_eq_bot_of_not_p9
#print axioms Paper2.R2_orthogonal_joint_decomposition
-- R3 / Theorem 3.2 instance
#print axioms Paper4.Aalpha_two_thirds
#print axioms Paper4.eigA_eq_collisionSpace
#print axioms Paper4.finrank_eigA
#print axioms Paper4.ker_Aalpha
-- Corollary 7.1 (unconditional)
#print axioms Paper4.cor_7_1_exact_rubik_collision_quotient
-- exact α-interpolation spectrum
#print axioms Paper4.alpha_spectrum_zero
#print axioms Paper4.alpha_spectrum_one
#print axioms Paper4.alpha_spectrum_two_sevenths
#print axioms Paper4.alpha_spectrum_two_fifths
#print axioms Paper4.alpha_spectrum_one_half
#print axioms Paper4.alpha_spectrum_four_fifths
-- finite P₉ census
#print axioms Paper4.thm_5_1_pair_counts
#print axioms Paper4.thm_5_1_interior_critical_set
#print axioms Paper4.collision_iff
#print axioms Paper4.thm_5_1_critical_quotient_data
#print axioms Paper4.thm_5_1_unique_interior_maximum
#print axioms Paper4.collision_param_mem_table
#print axioms Paper4.cor_5_2_weighted_quotient_two_thirds
-- imported Paper I v3 facts
#print axioms RubikSpectralCert.joint_spectrum
#print axioms RubikSpectralCert.census
#print axioms RubikSpectralCert.QT_HT_comm
#print axioms RubikSpectralCert.Aall_eq
