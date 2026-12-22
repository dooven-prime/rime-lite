import Paper3

/-!
# Axiom Audit for the Paper III v3.0 Lean companion

Every audited declaration below must depend only on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (or a subset thereof), with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- Abstract finite-dimensional theorems (Paper III Sections 2--4)
#print axioms Paper3.linearMap_comp_eq_zero_iff_range_le_ker
#print axioms Paper3.linearMap_comp_ne_zero_iff_exists_range
#print axioms Paper3.linearMap_comp_ne_zero_of_injective_on_range
#print axioms Paper3.linearMap_comp_ne_zero_of_range_eq
#print axioms Paper3.OrthogonalProjectorFamily.transport_noninvariance
#print axioms Paper3.OrthogonalProjectorFamily.frobSq_commutator_eq_two_mul_outgoing
#print axioms Paper3.OrthogonalProjectorFamily.frobSq_outgoing
#print axioms Paper3.OrthogonalProjectorFamily.incoming_eq_outgoing
#print axioms Paper3.OrthogonalProjectorFamily.no_outgoing_edge_iff_commute
#print axioms Paper3.composition_ne_zero_imp_factors
#print axioms Paper3.twoStepComposition_imp_twoStepSupport
#print axioms Paper3.compositionGraph_subset_supportGraphSq
#print axioms Paper3.image_kernel_criterion
#print axioms Paper3.mul_eq_zero_iff_forall_mulVec
#print axioms Paper3.mul_ne_zero_iff_not_range_le_ker
#print axioms Paper3.promotion_criterion
#print axioms Paper3.promotion_of_injective_on_range
#print axioms Paper3.promotion_of_range_eq
#print axioms Paper3.block_component_eq_zero
#print axioms Paper3.no_block_switching
#print axioms Paper3.routedComposition_nil
#print axioms Paper3.routedComposition_cons
#print axioms Paper3.all_length_block_obstruction
#print axioms Paper3.direct_block_obstruction
#print axioms Paper3.two_step_block_obstruction

-- Exact 228-dimensional Rubik realization (Paper III Section 5)
#print axioms Paper3.PiB_blockDecomposition
#print axioms Paper3.Q_blockPreserving
#print axioms Paper3.rho_blockPreserving
#print axioms Paper3.rubikProjectors
#print axioms Paper3.blockSupported_iff
#print axioms Paper3.mem_blockSupp_iff
#print axioms Paper3.exact_blockSupp_table
#print axioms Paper3.supportEdge_iff_directEdge
#print axioms Paper3.exact_10_edge_support_graph
#print axioms Paper3.supportEdge_symm
#print axioms Paper3.disjointB_iff
#print axioms Paper3.graphOnlyPairB_eq_canonicalFive
#print axioms Paper3.disjoint_pairs_census
#print axioms Paper3.direct_vanishing_of_disjoint
#print axioms Paper3.all_length_vanishing_of_disjoint
#print axioms Paper3.all_length_vanishing_indexed
#print axioms Paper3.canonicalFive_disjoint
#print axioms Paper3.canonicalFive_graph_data
#print axioms Paper3.canonicalFive_adjacent_edges_nonzero
#print axioms Paper3.canonicalFive_two_step_vanishing
#print axioms Paper3.canonicalFive_all_length_vanishing
#print axioms Paper3.canonicalFive_pathObstruction
#print axioms Paper3.graph_only_pairs_classification
#print axioms Paper3.canonicalFive_two_step_vanishing_any_intermediate
#print axioms Paper3.S6_S9_intermediates
#print axioms Paper3.canonicalFive_pathObstruction_any_intermediate

-- Exact all-distance census of block-disjoint endpoint pairs
#print axioms Paper3.censusDistanceTwoPairs_exact
#print axioms Paper3.censusDistanceThreePairs_exact
#print axioms Paper3.censusDistanceFourPairs_exact
#print axioms Paper3.censusDisconnectedPairs_exact
#print axioms Paper3.censusDistanceTwoPairs_card
#print axioms Paper3.censusDistanceThreePairs_card
#print axioms Paper3.censusDistanceFourPairs_card
#print axioms Paper3.censusDisconnectedPairs_card
#print axioms Paper3.censusDisjointPairs_exact
#print axioms Paper3.censusDistanceClasses_exhaust_disjointPairs
#print axioms Paper3.censusReachableDisjointPairs_card
#print axioms Paper3.censusDisjointPairs_card
