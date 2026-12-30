import Paper27

/-!
# Paper XXVII v2.0 Axiom Audit

Report the axiom dependencies of the listed declarations. The permitted
dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
-/

-- General-n mass & corridor identities
#print axioms Rime.Paper27.two_mul_collisionMass
#print axioms Rime.Paper27.maturity_pointMass
#print axioms Rime.Paper27.corridor_surplus_eq
#print axioms Rime.Paper27.surplus_telescope
#print axioms Rime.Paper27.reset_surplus_telescope

-- General-n credit arithmetic & carrier condition
#print axioms Rime.Paper27.credit_split_heavy_comb
#print axioms Rime.Paper27.credit_split_fallback
#print axioms Rime.Paper27.credit_split_n7
#print axioms Rime.Paper27.budget_of_nMinusOneOne
#print axioms Rime.Paper27.budget_of_nMinusTwoTwo
#print axioms Rime.Paper27.carrierCondition_iff_secondP2D

-- Relation-valued interface & lossy endpoint quotient
#print axioms Rime.Paper27.not_descends_of_lossy_witness
#print axioms Rime.Paper27.no_factor_of_lossy_witness

-- Concrete bridge to vendored Rime.Paper28
#print axioms Rime.Paper27.corridor_surplusLaw
#print axioms Rime.Paper27.corridor_creditLaw
#print axioms Rime.Paper27.corridor_comp_creditLaw
#print axioms Rime.Paper27.macro_budget_drop
#print axioms Rime.Paper27.ProofInterface.reaches_of_descentCertified
#print axioms Rime.Paper27.returnChain_of_interfaces

-- n = 6 symbolic lemmas (§3)
#print axioms Rime.Paper27.N6.exists_a_le_two
#print axioms Rime.Paper27.N6.non_strict_resets_support
#print axioms Rime.Paper27.N6.lemma_3_1_short_entry
#print axioms Rime.Paper27.N6.sigma6_predIdem6
#print axioms Rime.Paper27.N6.lemma_3_4_predecessor_comb

-- n = 7 carrier & packet recursion (§5)
#print axioms Rime.Paper27.N7.ambient_selected_counts
#print axioms Rime.Paper27.N7.lemma_5_1_carrier_reconstruction
#print axioms Rime.Paper27.N7.lemma_5_2_packet_recursion

-- n = 7 Five-Cell Elimination (§6 and its supplement)
#print axioms Rime.Paper27.N7.dist4_lower_bound
#print axioms Rime.Paper27.N7.dist3_lower_bound
#print axioms Rime.Paper27.N7.all_five_dist4_valid
#print axioms Rime.Paper27.N7.all_five_exit4_valid
#print axioms Rime.Paper27.N7.all_five_r3_valid
#print axioms Rime.Paper27.N7.lemma_6_1_empty_shallow_cell
#print axioms Rime.Paper27.N7.lemma_6_2_and_6_3_exhaustion
#print axioms Rime.Paper27.N7.lemma_6_4_heavy_pair_exits
#print axioms Rime.Paper27.N7.corollary_6_5_five_negative_spectra
#print axioms Rime.Paper27.N7.offset_one_absent_all_five_negative_cells

-- n = 7 Low-Transport (§7)
#print axioms Rime.Paper27.N7.all_67_witnesses_valid
#print axioms Rime.Paper27.N7.lemma_7_1_transposition_landing
#print axioms Rime.Paper27.N7.lemma_7_2_three_cycle_landing
#print axioms Rime.Paper27.N7.theorem_7_3_low_transport

-- n = 7 27-credit closure (§8)
#print axioms Rime.Paper27.N7.universal_offset_one_tail
#print axioms Rime.Paper27.N7.all_35_selected_reset_verified
#print axioms Rime.Paper27.N7.predecessor_boundary_p6d_comb
#print axioms Rime.Paper27.N7.theorem_8_1_extremal_carrier_closure

-- Lossy endpoint quotient family, all n >= 7 (integrated from lossy-proof/)
#print axioms Rime.Paper27.Lossy.runAct_nil
#print axioms Rime.Paper27.Lossy.runAct_cons
#print axioms Rime.Paper27.Lossy.runAct_append
#print axioms Rime.Paper27.Lossy.finSumAux_congr
#print axioms Rime.Paper27.Lossy.finSum_congr
#print axioms Rime.Paper27.Lossy.finSumAux_zero
#print axioms Rime.Paper27.Lossy.finSumAux_single
#print axioms Rime.Paper27.Lossy.finSum_single
#print axioms Rime.Paper27.Lossy.finSumAux_add
#print axioms Rime.Paper27.Lossy.finSum_add
#print axioms Rime.Paper27.Lossy.finSum_pair
#print axioms Rime.Paper27.Lossy.runMass_nil
#print axioms Rime.Paper27.Lossy.runMass_cons
#print axioms Rime.Paper27.Lossy.runMass_append
#print axioms Rime.Paper27.Lossy.actP_eq_iff
#print axioms Rime.Paper27.Lossy.stepMass_p
#print axioms Rime.Paper27.Lossy.actD_val
#print axioms Rime.Paper27.Lossy.stepMass_d
#print axioms Rime.Paper27.Lossy.finSum_prevFin
#print axioms Rime.Paper27.Lossy.rank_stepMass_p
#print axioms Rime.Paper27.Lossy.finSum_update_eq
#print axioms Rime.Paper27.Lossy.finSum_swap
#print axioms Rime.Paper27.Lossy.rank_stepMass_d
#print axioms Rime.Paper27.Lossy.rankPreserving_append
#print axioms Rime.Paper27.Lossy.rank_of_rankPreserving
#print axioms Rime.Paper27.Lossy.strictExit_last_d
#print axioms Rime.Paper27.Lossy.CertBST.lookup_prop
#print axioms Rime.Paper27.Lossy.cert7_m0
#print axioms Rime.Paper27.Lossy.cert7_all
#print axioms Rime.Paper27.Lossy.cert8_m0
#print axioms Rime.Paper27.Lossy.cert8_all
#print axioms Rime.Paper27.Lossy.cert9_m0
#print axioms Rime.Paper27.Lossy.cert9_all
#print axioms Rime.Paper27.Lossy.div_mod_succ_lt
#print axioms Rime.Paper27.Lossy.div_mod_succ_eq
#print axioms Rime.Paper27.Lossy.div_mod_pred_pos
#print axioms Rime.Paper27.Lossy.runAct_replicate_p
#print axioms Rime.Paper27.Lossy.prevFin_eq_shiftBack1
#print axioms Rime.Paper27.Lossy.runMass_replicate_p
#print axioms Rime.Paper27.Lossy.rankPreserving_replicate_p
#print axioms Rime.Paper27.Lossy.carrierMass_eq_m0Spec
#print axioms Rime.Paper27.Lossy.w1Gen_length
#print axioms Rime.Paper27.Lossy.w2Gen_length
#print axioms Rime.Paper27.Lossy.runMass_w1Pre
#print axioms Rime.Paper27.Lossy.runMass_w2Pre
#print axioms Rime.Paper27.Lossy.w1Gen_isStrictExit
#print axioms Rime.Paper27.Lossy.w2Gen_isStrictExit
#print axioms Rime.Paper27.Lossy.packet_separation_ge9
#print axioms Rime.Paper27.Lossy.liftRun_nil
#print axioms Rime.Paper27.Lossy.liftRun_cons
#print axioms Rime.Paper27.Lossy.liftStep_le
#print axioms Rime.Paper27.Lossy.liftRun_le_add_len
#print axioms Rime.Paper27.Lossy.phi_liftStep_d
#print axioms Rime.Paper27.Lossy.phi_liftStep_p
#print axioms Rime.Paper27.Lossy.phi_liftRun_le
#print axioms Rime.Paper27.Lossy.liftStep_ge_barrier
#print axioms Rime.Paper27.Lossy.liftRun_ge_barrier
#print axioms Rime.Paper27.Lossy.liftRun_lt_barrier
#print axioms Rime.Paper27.Lossy.liftStep_two_invariant
#print axioms Rime.Paper27.Lossy.liftRun_two_invariant
#print axioms Rime.Paper27.Lossy.liftRun_eq_add_len_forall
#print axioms Rime.Paper27.Lossy.word_shape_of_forced_p
#print axioms Rime.Paper27.Lossy.four_words_ne_mPreSpec
#print axioms Rime.Paper27.Lossy.preimage_mtSpec_eq_mPreSpec
#print axioms Rime.Paper27.Lossy.strictExit_length_ge_ge10
#print axioms Rime.Paper27.Lossy.w1Gen_isShortestStrictExit
#print axioms Rime.Paper27.Lossy.w2Gen_isShortestStrictExit
#print axioms Rime.Paper27.Lossy.foldl_rankL_append
#print axioms Rime.Paper27.Lossy.foldl_rankL_shift
#print axioms Rime.Paper27.Lossy.rankL_ofFn
#print axioms Rime.Paper27.Lossy.stepPL_ofFn
#print axioms Rime.Paper27.Lossy.stepDL_ofFn
#print axioms Rime.Paper27.Lossy.cert_lower_bound
#print axioms Rime.Paper27.Lossy.rankPreserving_of_bool
#print axioms Rime.Paper27.Lossy.mass_eq_of_ofFn_eq
#print axioms Rime.Paper27.Lossy.case_n7
#print axioms Rime.Paper27.Lossy.case_n8
#print axioms Rime.Paper27.Lossy.case_n9
#print axioms Rime.Paper27.Lossy.lossy_endpoint_quotient_all_n
#print axioms Rime.Paper27.Lossy.lossy_endpoint_quotient_no_factorization

-- Lossy.EndpointQuotient: packet identity does not factor through the mass endpoint
#print axioms Rime.Paper27.Lossy.lossyRep₁
#print axioms Rime.Paper27.Lossy.lossyRep₂
#print axioms Rime.Paper27.Lossy.lossyRep_tied_and_separated
#print axioms Rime.Paper27.Lossy.endpoint_quotient_witness
#print axioms Rime.Paper27.Lossy.endpoint_quotient_no_factor_all_n
#print axioms Rime.Paper27.Lossy.endpoint_quotient_no_factor_all_n_unfolded

-- CreditBridge: fixed toTypedLifts semantics (failed lifts retained, post-hoc GoodChannel)
#print axioms Rime.Paper27.reaches_iff_exists_goodChannel
#print axioms Rime.Paper27.ProofInterface.failed_lift_retained
#print axioms Rime.Paper27.ProofInterface.goodChannel_of_descentCertified

-- TypedTransfer and RawToTypedBridge: replay, handoff, and projectable origins
#print axioms Rime.Paper27.sumFin_bijection
#print axioms Rime.Paper27.TypedPacketState.toMass_totalMass
#print axioms Rime.Paper27.packetMass_applyWord
#print axioms Rime.Paper27.TypedPacketState.toMass_stepWord
#print axioms Rime.Paper27.PacketAtomBijection.preserves_toMass
#print axioms Rime.Paper27.PacketAtomBijection.preserves_maturity
#print axioms Rime.Paper27.PacketAtomBijection.preserves_budget
#print axioms Rime.Paper27.PacketAtomBijection.preserves_distinguished
#print axioms Rime.Paper27.TypedHandoff.preserves_maturity
#print axioms Rime.Paper27.TypedHandoff.preserves_budget
#print axioms Rime.Paper27.wellTyped_canonical_of_handoff
#print axioms Rime.Paper27.ProjectableUnitTransfer.toProjectableTransferFiber
#print axioms Rime.Paper27.TypedTransferLift.toProjectableUnitTransfer
#print axioms Rime.Paper27.RawToTypedBridge.projectable_origin
#print axioms Rime.Paper27.rawToTypedBridge_implies_POS
#print axioms Rime.Paper27.N7.ext_firstExit_ranks_all_35
#print axioms Rime.Paper27.N7.ext_raw_origin_supply_all_35
#print axioms Rime.Paper27.N7.extRank4Canonical_wellTyped
#print axioms Rime.Paper27.N7.ext_faithful_bridge_all_35
#print axioms Rime.Paper27.N7.ext_finite_POS_from_faithful_bridge_all_35

-- CanonicalAlignment: general-n symbolic adapter -> canonical alignment
#print axioms Rime.Paper27.Macro.observable_toCanonicalPath12
#print axioms Rime.Paper27.Macro.toCanonicalPath12_injective
#print axioms Rime.Paper27.symbolicAdapterAlignment_return_transport
#print axioms Rime.Paper27.symbolicAdapterAlignment_existential_transport

-- N7.ExtBridge: concrete ext ReturnChain, non-identity handoffs, failed-channel control, POS, Alignment
#print axioms Rime.Paper27.N7.extRank4Canonical_toMass
#print axioms Rime.Paper27.N7.ext_handoff_all_35
#print axioms Rime.Paper27.N7.extHandoff_nonidentity
#print axioms Rime.Paper27.N7.ext_upper_failed_channel_control
#print axioms Rime.Paper27.N7.ext_upper_reaches
#print axioms Rime.Paper27.N7.ext_lower_reaches
#print axioms Rime.Paper27.N7.ext_returnChain_all_35
#print axioms Rime.Paper27.N7.extReturnChain
#print axioms Rime.Paper27.N7.ext_telescoped_credit_all_35
#print axioms Rime.Paper27.N7.ext_finite_POS_all_35
#print axioms Rime.Paper27.N7.ext_alignment_return_transport_all_35

-- N6.EntryClassification and its certificate modules (n = 6 Theorem 3.5)
#print axioms Rime.Paper27.N6.Cert.checkCert_sound
#print axioms Rime.Paper27.N6.Cert.nonSyncWitnessB_sound
#print axioms Rime.Paper27.N6.Cert.nonSyncWitnessB_not_sync
#print axioms Rime.Paper27.N6.Cert.checkTable_exit_edge
#print axioms Rime.Paper27.N6.Cert.checkTableExact_exit_realizable
#print axioms Rime.Paper27.N6.Cert.checkBase_neg_sound
#print axioms Rime.Paper27.N6.Cert.checkNoTypeI_sound
#print axioms Rime.Paper27.N6.Cert.noTypeI_014320_sound
#print axioms Rime.Paper27.N6.Cert.noTypeI_032140_sound
#print axioms Rime.Paper27.N6.Cert.noTypeI_102503_sound
#print axioms Rime.Paper27.N6.Cert.noTypeI_403205_sound
#print axioms Rime.Paper27.N6.Cert.scope_counts
#print axioms Rime.Paper27.N6.Cert.scope_partition
#print axioms Rime.Paper27.N6.Cert.rooted1800_nodup
#print axioms Rime.Paper27.N6.Cert.nonsync96_nodup
#print axioms Rime.Paper27.N6.Cert.sync1704_nodup
#print axioms Rime.Paper27.N6.Cert.rooted1800_all_rooted
#print axioms Rime.Paper27.N6.Cert.nonsync96_witness
#print axioms Rime.Paper27.N6.Cert.sync1704_no_block_witness
#print axioms Rime.Paper27.N6.Cert.shard01_sound
#print axioms Rime.Paper27.N6.Cert.shard02_sound
#print axioms Rime.Paper27.N6.Cert.shard03_sound
#print axioms Rime.Paper27.N6.Cert.shard04_sound
#print axioms Rime.Paper27.N6.Cert.shard05_sound
#print axioms Rime.Paper27.N6.Cert.shard06_sound
#print axioms Rime.Paper27.N6.Cert.shard07_sound
#print axioms Rime.Paper27.N6.Cert.shard08_sound
#print axioms Rime.Paper27.N6.Cert.shard09_sound
#print axioms Rime.Paper27.N6.Cert.shard10_sound
#print axioms Rime.Paper27.N6.Cert.shard11_sound
#print axioms Rime.Paper27.N6.Cert.shard12_sound
#print axioms Rime.Paper27.N6.Cert.shard13_sound
#print axioms Rime.Paper27.N6.Cert.shard14_sound
#print axioms Rime.Paper27.N6.Cert.shard15_sound
#print axioms Rime.Paper27.N6.Cert.shard16_sound
#print axioms Rime.Paper27.N6.allCerts1704_sound
#print axioms Rime.Paper27.N6.allCerts1704_defects_eq
#print axioms Rime.Paper27.N6.allCerts1704_type_counts
#print axioms Rime.Paper27.N6.allCerts1704_typeII_defects
#print axioms Rime.Paper27.N6.theorem_3_5_scope_partition
#print axioms Rime.Paper27.N6.theorem_3_5_nonsync_96
#print axioms Rime.Paper27.N6.theorem_3_5_sync_1704
#print axioms Rime.Paper27.N6.theorem_3_5_typeII_only_4
