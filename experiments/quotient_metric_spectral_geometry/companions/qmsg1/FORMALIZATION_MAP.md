# QMSG-1 theorem-to-source correspondence

All filenames below are relative to `lean/QMSG/`. The dedicated
`QMSG1Audit.lean` selects 41 declarations from the owning manuscript's
finite interfaces. It is not the old, broader exploratory audit.

| Manuscript | Owners and representative interfaces |
| --- | --- |
| Section 2, literal words, pushforward and quotient blocks | `MarkedWalkCounts.lean`: `words_nodup`, `count_pos_iff`, `pow_adjacency_apply`, `count_pushforward`; `KernelSpectralBound.lean`: `fibreAverage_apply`, `fibreMeanZero_finrank`, `newWalkBlock_eq_walk_mul_compl`; `MarkedCoefficientDetection.lean`: `walkOperator_mul_fibreAverage_apply` |
| Section 3, minimum lift and maximal premium | `QuotientCost.lean`: `fibre_minimum_attained`, `maximumPremium_eq_kernelRadius` |
| Proposition 3.1, kernel systole and ball injectivity | `KernelSystole.lean`: `kernelSystole_attained`, `injOn_metricBall_iff`, `injOn_metricBall_radius_isGreatest` |
| Theorem 3.2, sharp second-lift envelope | `FibreCostSeparation.lean`: `lift_premium_ge_systole_sub_twice_distance`, `fibrePremiumCount_eq_one`; `SharpFibreSeparation.lean`: `secondLiftPremium_eq_of_shortest`, `half_systole_layer_witness`, `sharp_secondLiftPremium_at_distance` |
| Theorem 4.1, first global moment mismatch | `KernelMomentMatching.lean`: `return_count_gap`, `normalized_old_sub_new_eq_kernel_counts`, `normalized_moment_strict_iff_kernel_word`, `first_normalized_moment_mismatch` |
| Theorem 4.2 and Corollary 4.3, labelled detection and onset envelope | `MarkedCoefficientDetection.lean`: `liftCoefficientGap_eq_other_counts`, `liftCoefficientGap_pos_iff`, `first_liftCoefficientGap_at_quotient_plus_premium`, `liftCoefficientGap_one_eq_moment_gap`, `first_moment_mismatch_determines_local_onset_envelope`, `first_walkCoefficient_positive` |
| Section 5, even-return integer certificate and spectral bound | `KernelReturnGram.lean`: `residual_gram`, `even_error_isGreatest`, `fibre_exact_words_of_even_return`, `kernelRadius_le_of_even_return`; `KernelSpectralBound.lean`: `trace_newWalkBlock_le`, `even_return_ge_uniform`, `kernelRadius_le_of_new_modes` |
| Section 6, finite integer height consequences | `ArithmeticHeightObstruction.lean`: `wordFraction_spec`, `kernel_word_height`, `reduction_injOn_wordBall`; `ArithmeticFibreConsequences.lean`: `normalized_moments_match_of_height`, `log_div_lt_kernelSystole`, `fibrePremiumCount_eq_one_of_height` |

The exact Lean types retain their hypotheses: marked alphabet multiplicity,
quotient incidence, generation where minima are taken, inverse symmetry
where self-adjointness is used, and supplied spectral estimates where
required. The explicit source types are authoritative.

The character estimate under Dirichlet GRH and the asymptotic assembly in
Section 6 are paper arguments using Jao--Miller--Venkatesan, not Lean
conclusions. Papers VIII and XLVII provide context, not proof premises.
The Heisenberg enumeration branch is not a premise of this proof chain.
