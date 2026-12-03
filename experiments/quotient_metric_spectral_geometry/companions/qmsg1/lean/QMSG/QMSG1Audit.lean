import QMSG.ArithmeticFibreConsequences
import QMSG.MarkedCoefficientDetection

/-! The 41 interfaces named by the QMSG-1 manuscript-to-source map.
The GRH estimate and asymptotic assembly remain paper arguments. -/

#print axioms QMSG.MarkedWalk.words_nodup
#print axioms QMSG.MarkedWalk.count_pos_iff
#print axioms QMSG.MarkedWalk.pow_adjacency_apply
#print axioms QMSG.MarkedWalk.count_pushforward
#print axioms QMSG.MarkedWalk.fibreAverage_apply
#print axioms QMSG.MarkedWalk.fibreMeanZero_finrank
#print axioms QMSG.MarkedWalk.newWalkBlock_eq_walk_mul_compl
#print axioms QMSG.MarkedWalk.walkOperator_mul_fibreAverage_apply
#print axioms QMSG.GeneratingAlphabet.fibre_minimum_attained
#print axioms QMSG.GeneratingAlphabet.maximumPremium_eq_kernelRadius
#print axioms QMSG.GeneratingAlphabet.kernelSystole_attained
#print axioms QMSG.GeneratingAlphabet.injOn_metricBall_iff
#print axioms QMSG.GeneratingAlphabet.injOn_metricBall_radius_isGreatest
#print axioms QMSG.GeneratingAlphabet.lift_premium_ge_systole_sub_twice_distance
#print axioms QMSG.GeneratingAlphabet.fibrePremiumCount_eq_one
#print axioms QMSG.GeneratingAlphabet.secondLiftPremium_eq_of_shortest
#print axioms QMSG.GeneratingAlphabet.half_systole_layer_witness
#print axioms QMSG.GeneratingAlphabet.sharp_secondLiftPremium_at_distance
#print axioms QMSG.MarkedWalk.return_count_gap
#print axioms QMSG.MarkedWalk.normalized_old_sub_new_eq_kernel_counts
#print axioms QMSG.MarkedWalk.normalized_moment_strict_iff_kernel_word
#print axioms QMSG.MarkedWalk.first_normalized_moment_mismatch
#print axioms QMSG.MarkedWalk.liftCoefficientGap_eq_other_counts
#print axioms QMSG.MarkedWalk.liftCoefficientGap_pos_iff
#print axioms QMSG.MarkedWalk.first_liftCoefficientGap_at_quotient_plus_premium
#print axioms QMSG.MarkedWalk.liftCoefficientGap_one_eq_moment_gap
#print axioms QMSG.MarkedWalk.first_moment_mismatch_determines_local_onset_envelope
#print axioms QMSG.MarkedWalk.first_walkCoefficient_positive
#print axioms QMSG.MarkedWalk.residual_gram
#print axioms QMSG.MarkedWalk.even_error_isGreatest
#print axioms QMSG.MarkedWalk.fibre_exact_words_of_even_return
#print axioms QMSG.MarkedWalk.kernelRadius_le_of_even_return
#print axioms QMSG.MarkedWalk.trace_newWalkBlock_le
#print axioms QMSG.MarkedWalk.even_return_ge_uniform
#print axioms QMSG.MarkedWalk.kernelRadius_le_of_new_modes
#print axioms QMSG.ArithmeticHeight.wordFraction_spec
#print axioms QMSG.ArithmeticHeight.kernel_word_height
#print axioms QMSG.ArithmeticHeight.reduction_injOn_wordBall
#print axioms QMSG.ArithmeticHeight.normalized_moments_match_of_height
#print axioms QMSG.ArithmeticHeight.log_div_lt_kernelSystole
#print axioms QMSG.ArithmeticHeight.fibrePremiumCount_eq_one_of_height
