import Paper2

/-! Axiom audit for the Paper II v3.0 Lean companion. Every listed declaration must depend
only on `[propext, Classical.choice, Quot.sound]` (or a subset). -/

-- Paper2.Projectors
#print axioms Paper2.Q_mul_self
#print axioms Paper2.Q_mul_ne
#print axioms Paper2.Q_sum
#print axioms Paper2.QT_mul_Q
#print axioms Paper2.HT_mul_Q
#print axioms Paper2.Q_range_eq_E
#print axioms Paper2.Q_isHermitian
#print axioms Paper2.Q_ne_zero
#print axioms Paper2.Q_mem_BQH
#print axioms Paper2.BQH_mul_Q
#print axioms Paper2.prop_5_1_primitive_idempotents

-- Paper2.DirectGraph
#print axioms Paper2.cp_block_zero_iff
#print axioms Paper2.ep_block_zero_iff
#print axioms Paper2.co_block_zero_iff
#print axioms Paper2.eo_block_zero_iff
#print axioms Paper2.directEdge_iff_anyBlockEdge
#print axioms Paper2.directEdge_symm
#print axioms Paper2.cpEdge_table
#print axioms Paper2.epEdge_table
#print axioms Paper2.coEdge_table
#print axioms Paper2.eoEdge_table
#print axioms Paper2.exact_10_edge_direct_graph
#print axioms Paper2.exact_edge_block_locality
#print axioms Paper2.degreeK_eq_card
#print axioms Paper2.exact_degree_sequence
#print axioms Paper2.S1_offdiag_zero
#print axioms Paper2.S1_exact_G_invariance

-- Paper2.CommutatorSupport
#print axioms Paper2.axisQuarterMoves_spec
#print axioms Paper2.QT_axis_eq
#print axioms Paper2.QT_axis_cp_comm
#print axioms Paper2.QT_axis_ep_noncomm
#print axioms Paper2.QT_axis_co_noncomm
#print axioms Paper2.QT_axis_eo_noncomm
#print axioms Paper2.QT_axis_noncomm
#print axioms Paper2.hasNoncommSupport_iff
#print axioms Paper2.mem_suppNc_iff
#print axioms Paper2.hasNoncommSupportB_eq
#print axioms Paper2.suppNc_eq_table
#print axioms Paper2.exact_sectorRestricted_action_support_table
#print axioms Paper2.Qcp_eq_zero_iff
#print axioms Paper2.Qep_eq_zero_iff
#print axioms Paper2.Qco_eq_zero_iff
#print axioms Paper2.Qeo_eq_zero_iff
#print axioms Paper2.blockOccupied_iff
#print axioms Paper2.mem_blockSupp_iff
#print axioms Paper2.exact_blockSupp_table
#print axioms Paper2.blockNoncomm_cp
#print axioms Paper2.blockNoncomm_ep
#print axioms Paper2.blockNoncomm_co
#print axioms Paper2.blockNoncomm_eo
#print axioms Paper2.blockNoncomm_iff
#print axioms Paper2.hasRegisteredSupport_iff
#print axioms Paper2.mem_suppNcReg_iff
#print axioms Paper2.exact_suppNc_table
#print axioms Paper2.registered_vs_action_support
#print axioms Paper2.exact_overlap_15_decomposition
#print axioms Paper2.typeI_edges_certified
#print axioms Paper2.false_positive_nonedges_certified
#print axioms Paper2.unique_typeII_edge
#print axioms Paper2.action_support_overlap_count

-- Paper2.Hermitian (exact Hermitian base, formerly the Paper IV bridge module)
#print axioms Paper2.rho_conjTranspose
#print axioms Paper2.QT_isHermitian
#print axioms Paper2.HT_isHermitian
#print axioms Paper2.QT_HT_commute
#print axioms Paper2.R1_hermitian_commuting

-- Paper2.Joint (exact orthogonal joint decomposition P9)
#print axioms Paper2.p9_injective
#print axioms Paper2.finrank_E
#print axioms Paper2.E_orthogonal
#print axioms Paper2.E_iSup_eq_top
#print axioms Paper2.jointSpace_eq_bot_of_not_p9
#print axioms Paper2.R2_orthogonal_joint_decomposition

-- Paper2.Interface (stable downstream API)
#print axioms Paper2.QT_comm_HT
#print axioms Paper2.p9Q_eq
#print axioms Paper2.p9H_eq
#print axioms Paper2.Q_complete_orthogonal_family
#print axioms Paper2.Q_blockDiag4
#print axioms Paper2.rho_blockDiag4
#print axioms Paper2.QT_eq_sum_Q
#print axioms Paper2.HT_eq_sum_Q
#print axioms Paper2.directEdge_iff
#print axioms Paper2.exact_10_edges
