import Paper20

/-!
# Paper XX v2.0 Axiom Audit

Prints the exact axioms used by every main theorem in `Paper20`. Every declaration must use
only a subset of `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero
`Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms Paper20.S1_outgoing_zero
#print axioms Paper20.S1_incoming_zero
#print axioms Paper20.S1_comm_Q
#print axioms Paper20.S1_comm_steps
#print axioms Paper20.S1_depth2_factor_zero_from
#print axioms Paper20.S1_depth2_factor_zero_to
#print axioms Paper20.S1_depth2_product_zero_from
#print axioms Paper20.S1_depth2_product_zero_to
#print axioms Paper20.S1_depth0_zero_from
#print axioms Paper20.S1_depth0_zero_to
#print axioms Paper20.S1_all_depth_zero_from
#print axioms Paper20.S1_all_depth_zero_to
#print axioms Paper20.S1_all_depth_factor_zero_witness
#print axioms Paper20.auditedTwelvePairs_length
#print axioms Paper20.auditedTwelvePairs_nodup
#print axioms Paper20.overlapsB_iff
#print axioms Paper20.overlappingBlockSupport_iff_exists_block
#print axioms Paper20.auditedTwelvePairs_exact_S1_characterization
#print axioms Paper20.S1_no_supportEdge_from
#print axioms Paper20.S1_no_supportEdge_to
#print axioms Paper20.S1_not_supportReachable_from
#print axioms Paper20.S1_not_supportReachable_to
#print axioms Paper20.nonzero_reaches_S6
#print axioms Paper20.supportReachable_iff
#print axioms Paper20.auditedTwelvePairs_exact_graph_characterization
#print axioms Paper20.auditedTwelvePairs_depth2_factor_zero
#print axioms Paper20.auditedTwelvePairs_depth2_product_zero
#print axioms Paper20.auditedTwelvePairs_no_nontrivial_image_kernel
#print axioms Paper20.auditedTwelvePairs_all_depth_zero
#print axioms Paper20.orderedPairs_partition_counts
#print axioms Paper20.all_38_null_pairs_all_depth_zero
#print axioms Paper20.route_S3_to_S2_active
#print axioms Paper20.route_S7_to_S2_active
#print axioms Paper20.route_S2_to_S3_active
#print axioms Paper20.route_S4_to_S3_active
#print axioms Paper20.route_S5_to_S3_active
#print axioms Paper20.route_S3_to_S4_active
#print axioms Paper20.route_S7_to_S4_active
#print axioms Paper20.route_S3_to_S5_active
#print axioms Paper20.route_S7_to_S5_active
#print axioms Paper20.route_S2_to_S7_active
#print axioms Paper20.route_S4_to_S7_active
#print axioms Paper20.route_S5_to_S7_active
#print axioms Paper20.route_S8_to_S7_active
#print axioms Paper20.route_S7_to_S8_active
#print axioms Paper20.routed_nonzero_exists_extension
#print axioms Paper20.depthSpace_mono_of_sectorReturnSpan
#print axioms Paper20.rubik_halfTurn_return_sum
#print axioms Paper20.rubik_sectorReturnSpan
#print axioms Paper20.rubik_active_depth_profile
#print axioms Paper20.rubik_active_pair_count
