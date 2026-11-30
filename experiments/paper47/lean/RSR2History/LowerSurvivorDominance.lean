import RSR2History.LowerSurvivorReplay
import RSR2History.LowerSurvivorBudget
import RSR2History.LowerSurvivorExtrema
import RSR2History.LayerLocalSharpRoute

namespace RSR2History
open RSR2.Parametric AllRTransfer

private theorem upper_count_eq (H : List (EffectiveEvent n)) :
    upperCursorEventCount H = logTransferCount H + logLayerFusionCount true H := by
  induction H with
  | nil => rfl
  | cons e H ih =>
    cases e with
    | transfer B => simp [upperCursorEventCount, logTransferCount, logLayerFusionCount, ih]; omega
    | fusion l A B C =>
      cases l <;> simp [upperCursorEventCount, logTransferCount, logLayerFusionCount, ih] <;> omega

private theorem has_upper_fusion (H : List (EffectiveEvent n))
    (positive : 0 < logLayerFusionCount true H) :
    ∃ A B C, .fusion true A B C ∈ H := by
  induction H with
  | nil => simp [logLayerFusionCount] at positive
  | cons e H ih =>
    cases e with
    | transfer B =>
      obtain ⟨A, B, C, he⟩ := ih (by simpa [logLayerFusionCount] using positive)
      exact ⟨A, B, C, List.mem_cons_of_mem _ he⟩
    | fusion l A B C =>
      cases l with
      | false =>
        obtain ⟨A', B', C', he⟩ := ih (by simpa [logLayerFusionCount] using positive)
        exact ⟨A', B', C', List.mem_cons_of_mem _ he⟩
      | true => exact ⟨A, B, C, List.mem_cons_self⟩

private theorem lower_agrees_at {P Q : Placement n}
    (same : layerSlots P false = layerSlots Q false) (a : Fin n)
    (ha : (P a).1 = false) : P a = Q a := by
  have he := congrArg (fun slots : List (Finset (Fin n)) => slots[(P a).2.val]?) same
  simp [layerSlots, (P a).2.isLt] at he
  have hm : a ∈ packetAt P false (P a).2 := (mem_packetAt _ _ _ _).mpr (Prod.ext ha rfl)
  rw [he] at hm
  exact (show P a = (false, (P a).2) from Prod.ext ha rfl).trans
    ((mem_packetAt _ _ _ _).mp hm).symm

namespace LowerSurvivorReplayAccount

variable {n : Nat} [NeZero n] {hn : 1 < n} {Q : Placement n}
  {H : List (EffectiveEvent n)} {terminal : List (UpperFusionTree n)} {lowerCost : Nat}

theorem sharp_upper_finish (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost)
    (positive : 0 < upperCursorEventCount H) :
    ∃ finish, runLogged n hn a.afterLower finish = some (Q, []) ∧
      finish.length ≤ n*(n-1)-(n-terminal.length)^2 := by
  have hp := a.upper_port_nonempty positive
  have hc := (a.reserved_afterLower.forest_packet_cycle hn).symm.trans a.trace.target_cycle
  have hr : layerRank a.afterLower true = terminal.length := by
    simpa only [layerRank, forestPackets, List.length_map] using
      (a.reserved_afterLower.forest_packet_cycle hn).perm.length_eq.symm
  by_cases h2 : 2 ≤ terminal.length
  · have fixed := lower_agrees_at a.afterLower_lower
    have sameLower (x : Fin n) : (a.afterLower x).1 = false ↔ (Q x).1 = false := by
      constructor
      · intro hx
        rwa [← fixed x hx]
      · intro hx
        exact (congrArg Prod.fst (lower_agrees_at a.afterLower_lower.symm x hx)).symm.trans hx
    obtain ⟨word, hw, hl⟩ := layerLocal_upper_terminal_route hn sameLower fixed hp hc (by omega)
    exact ⟨word, hw, by rwa [hr] at hl⟩
  · have hpos : 0 < layerRank a.afterLower true := List.length_pos_of_mem
      (packetAt_mem_cyclicSignature _ _ _ hp)
    have hone : terminal.length = 1 := by omega
    refine ⟨a.upperFinish, a.upper_finish_run, ?_⟩
    have hlen := a.upper_bound
    rw [hone, show layerBudget n 1 = n-1 by simp [layerBudget]] at hlen
    have hcap : n*(n-1) = (n-1)^2+(n-1) := by
      have he : n-1+1=n := by omega
      nlinarith
    rw [hone, hcap]
    omega

private theorem schedule_debt (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) :
    a.schedule.debt ≤ (logTransferCount H-terminal.length).choose 2 := by
  have hb := forest_crossDefect_identity terminal
  have hm := forestMergeMass_balance terminal
  rw [a.leaf_count] at hm
  have he := a.schedule.debt_balance
  change forestGapDebt terminal = 0 + a.schedule.debt at he
  rw [zero_add] at he
  rw [he, show forestMergeMass terminal = logTransferCount H-terminal.length by omega] at hb
  omega

private theorem zero_site (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost)
    (ht : 0 < logTransferCount H) :
    ∃ i, i < logTransferCount H ∧ (a.site i).val = 0 := by
  obtain ⟨i, is, hi⟩ := List.exists_cons_of_ne_nil
    (show forestLeaves terminal ≠ [] by intro h; have hl := a.leaf_count; simp [h] at hl; omega)
  have hm : i ∈ forestLeaves terminal := by simp [hi]
  have hc := a.trace.toPath.complete_leaves (by simp [forestLeaves])
  exact ⟨i, List.mem_range.mp (hc.mem_iff.mp hm), by rw [a.site_index i hm, hi]; simp⟩

theorem relative_mixed_budget (a : LowerSurvivorReplayAccount n hn Q H terminal
      (packedLowerPrefixCost n hn (packedLowerLog H)))
    (hn3 : 3 ≤ n) (hl : 0 < lowerPacketCount Q) (ht : 0 < logTransferCount H) :
    ∃ w, runLogged n hn (seed n) w = some (Q, H) ∧
      w.length + 1 ≤ partitionDistance n hn (unorderedPacketBlocks n Q)
        (partition_attainable_of_endpoint n hn Q
          (endpoint_attainable_of_logged hn ⟨a.word, a.actual_run⟩)) +
        delayedChainTotalPremiumMaximum n hn3 := by
  let t := logTransferCount H
  let l := lowerPacketCount Q
  let r := terminal.length
  have hrank : r = upperPacketCount Q := a.terminal_rank.trans (layerRank_upper Q)
  have hm := forestMergeMass_balance terminal
  rw [a.leaf_count] at hm
  have hrt : r ≤ t := by omega
  have creditRun := a.actual_run
  obtain ⟨hf0, hf1, hblocks⟩ := singleton_layer_fusion_counts n hn creditRun
  have hlbal := runLogged_lower_packet_balance n hn a.word creditRun
  rw [seed_lowerPacketCount] at hlbal
  have hlt : l+t ≤ n := by dsimp [l,t]; omega
  have he := a.schedule.event_length_balance
  simp only [List.length_nil, zero_add] at he
  have hep : 0 < upperCursorEventCount H := by rw [upper_count_eq]; omega
  have hr : 0 < r := by
    have hp := a.upper_port_nonempty hep
    have hsig := (a.reserved_afterLower.forest_packet_cycle hn).perm.length_eq
    have hpos := List.length_pos_of_mem (packetAt_mem_cyclicSignature _ _ _ hp)
    simp only [forestPackets, List.length_map] at hsig
    omega
  obtain ⟨finish, hfinish, hfinishCap⟩ := a.sharp_upper_finish hep
  let w := a.replayWord ++ a.lowerFinish ++ finish
  have hw : runLogged n hn (seed n) w = some (Q,H) := by
    simp [w, runLogged_append, a.prefix_run, a.lower_finish_run, hfinish]
  have hlen : w.length = packedLowerPrefixCost n hn (packedLowerLog H) +
      a.schedule.cost + a.lowerFinish.length + finish.length := by
    simp [w, a.prefix_length, Nat.add_assoc]
  obtain ⟨c, hpath, _⟩ := runLogged_packedLower_projection a.word creditRun
  have hcredit := packedLowerPrefixCost_add_survivor_credit_le hpath
  rw [lowerConfigurationPacketCount_configuration, logFusionCount_packedLowerLog, hf0] at hcredit
  have hcredit' : packedLowerPrefixCost n hn (packedLowerLog H)+(l-1) ≤
      maxLowerExtractionCost n hn + (2*n-1)*(n-l-t) := by
    simpa only [l, t, Nat.sub_right_comm] using hcredit
  have hlow := a.lower_bound
  rw [layerRank_lower] at hlow
  have hb := partitionDistance_lower_bound_of_card n hn (unorderedPacketBlocks n Q)
    (partition_attainable_of_endpoint n hn Q
      (endpoint_attainable_of_logged hn ⟨a.word, a.actual_run⟩))
  rw [hblocks, ← hrank, ← Nat.sub_sub] at hb
  have hj := delayedChainTotalPremiumMaximum_add_singleBlockCost n hn3
  have hpay := a.schedule.payment
  have hd := a.schedule_debt
  refine ⟨w,hw,?_⟩
  by_cases hf : r < t
  · have hphase := a.schedule.forest_winding_phase_payment (a.zero_site ht)
      (has_upper_fusion H (by rw [hf1, ← hrank]; omega))
    have hc : a.schedule.cost ≤ (2*t-r)+(t-r).choose 2+n*(2*t-r-2) := by
      have hcount : upperCursorEventCount H = 2*t-r := by dsimp [r,t]; omega
      rw [hcount] at hphase hpay
      change a.schedule.debt ≤ (t-r).choose 2 at hd
      omega
    have hbudget := lowerSurvivor_fused_budget hn3 hl hr hf hlt
      ((Nat.le_add_right _ _).trans hcredit') hc hlow hfinishCap hb
    omega
  · have heq : r = t := by omega
    have hphase := a.schedule.forest_transfer_only_winding_phase_payment ht heq
    have hc : a.schedule.cost ≤ r+n*(r-1) := by
      have hcount : upperCursorEventCount H = t := by dsimp [r,t] at *; omega
      change a.schedule.debt ≤ (t-r).choose 2 at hd
      rw [← heq, Nat.sub_self, Nat.choose_zero_succ] at hd
      rw [hcount, ← heq] at hpay
      change n*a.schedule.windings + (a.site 0).val ≤ n*(t-1) + a.finalCursor.val at hphase
      rw [← heq] at hphase
      omega
    have hcredit'' : packedLowerPrefixCost n hn (packedLowerLog H)+(l-1) ≤
        maxLowerExtractionCost n hn + (2*n-1)*(n-l-r) := by
      rwa [heq]
    have hbudget := lowerSurvivor_unfused_budget hn3 hl hr (by omega)
      hcredit'' hc hlow hfinishCap hb
    omega

end LowerSurvivorReplayAccount

private theorem noTransfer_log (H : List (EffectiveEvent n)) (ht : logTransferCount H = 0) :
    (∀ e ∈ H, ∃ layer A B C, e = .fusion layer A B C) ∧
      logFusionCount H = H.length := by
  induction H with
  | nil => simp [logFusionCount]
  | cons e H ih =>
    cases e with
    | transfer B => simp [logTransferCount] at ht
    | fusion layer A B C =>
      obtain ⟨hf, hl⟩ := ih (by simpa [logTransferCount] using ht)
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim
        (fun he => ⟨layer,A,B,C,he⟩) (hf x), by simp [logFusionCount] at hl ⊢; omega⟩

theorem noTransfer_historyDistance_add_gap_le_delayed
    {n : Nat} [NeZero n] (hn3 : 3 ≤ n) (hn : 1 < n)
    {Q : Placement n} {H : List (EffectiveEvent n)} {word : List Letter}
    (run : runLogged n hn (seed n) word = some (Q,H))
    (ht : logTransferCount H = 0) (hl : 0 < lowerPacketCount Q) :
    historyDistance n hn Q H ⟨word,run⟩ + (2*n-3) ≤
      delayedChainTotalPremiumMaximum n hn3 := by
  obtain ⟨only, lengthEq⟩ := noTransfer_log H ht
  have hupper := runLogged_upper_packet_balance hn word run
  have hs : upperPacketCount (seed n) = 0 := by
    rw [← layerRank_upper, layerRank_eq_occupied_length]
    simp [occupiedSites, packetAt, seed]
  rw [hs, ht, Nat.zero_add] at hupper
  have hzero : upperPacketCount Q = 0 := by omega
  have hcount := (runLogged_resource_balance n hn word run).1
  rw [seed_totalPacketCount, lengthEq] at hcount
  unfold totalPacketCount at hcount
  have hl' : lowerPacketCount Q ≤ n := by omega
  have hlen : H.length = n-lowerPacketCount Q := by omega
  obtain ⟨R, replay, hreplay, same, hcost⟩ :=
    (runLogged_cyclicEventPath n hn word run).phaseFree_fusion_replay hn only
  obtain ⟨finish, hfinish, hfinlen⟩ := silent_preparation_short n hn R Q same
  have hbudget : silentBudget n R = layerBudget n (lowerPacketCount Q) := by
    rw [← rankBudget_layerRanks, same.ranks_eq, rankBudget_layerRanks]
    unfold silentBudget
    rw [layerRank_lower, layerRank_upper, hzero]
    simp [layerBudget]
  have hw : runLogged n hn (seed n) (replay ++ finish) = some (Q,H) := by
    simp [runLogged_append, hreplay, hfinish]
  have hmin : historyDistance n hn Q H ⟨word,run⟩ ≤ (replay ++ finish).length :=
    minimumWordLength_le _ ⟨word,run⟩ hw
  have hscalar := lowerSurvivor_noTransfer_budget hn3 hl hl'
  have hk := choose_two_le_maxLowerExtractionCost n hn
  have hj := delayedChainTotalPremiumMaximum_add_singleBlockCost n hn3
  rw [List.length_append] at hmin
  rw [hlen] at hcost
  rw [hbudget] at hfinlen
  omega

/-- Every observation retaining a lower atom is strictly below the delayed
maximum. The comparison uses the minimum of its own unordered partition. -/
theorem lowerSurvivor_totalPremium_add_one_le_delayed
    {n : Nat} [NeZero n] (hn : 3 ≤ n) (o : AttainableObservation n (by omega))
    (survivor : ∃ a, (o.val.1 a).1 = false) :
    totalObservationPremium n (by omega) o + 1 ≤ delayedChainTotalPremiumMaximum n hn := by
  rcases o with ⟨⟨Q,H⟩, attain⟩
  have witness := attain
  obtain ⟨word, hw⟩ := witness
  have hl : 0 < lowerPacketCount Q := by
    rw [← layerRank_lower]
    obtain ⟨a, ha⟩ := survivor
    exact List.length_pos_of_mem (packetAt_mem_cyclicSignature _ _ _
      ⟨a, (mem_packetAt _ _ _ _).mpr (Prod.ext ha rfl)⟩)
  have hn2 : 1 < n := by omega
  let ell := partitionDistance n hn2 (unorderedPacketBlocks n Q)
    (partition_attainable_of_endpoint n hn2 Q (endpoint_attainable_of_logged hn2 attain))
  change historyDistance n hn2 Q H attain - ell + 1 ≤ delayedChainTotalPremiumMaximum n hn
  by_cases ht : logTransferCount H = 0
  · have hb := noTransfer_historyDistance_add_gap_le_delayed hn hn2 hw ht hl
    change historyDistance n hn2 Q H attain + (2*n-3) ≤ _ at hb
    omega
  · obtain ⟨terminal, ⟨a⟩⟩ := runLogged_lower_survivor_replay hn2 word hw
    obtain ⟨w, hrun, hlen⟩ := a.relative_mixed_budget hn hl (Nat.pos_of_ne_zero ht)
    have hdist : historyDistance n hn2 Q H attain ≤ w.length :=
      minimumWordLength_le _ attain hrun
    have hpart := observationDistance_chain n hn2 Q H attain
    have hbase : ell ≤ historyDistance n hn2 Q H attain := hpart.1.trans hpart.2
    change w.length + 1 ≤ ell + delayedChainTotalPremiumMaximum n hn at hlen
    omega

theorem globalTotalObservationPremium_eq_delayed
    {n : Nat} [NeZero n] (hn : 3 ≤ n) :
    globalTotalObservationPremium n (by omega) = delayedChainTotalPremiumMaximum n hn := by
  apply (globalTotalObservationPremium_eq_delayed_iff_lowerSurvivorMulti_le hn).mpr
  exact Finset.sup_le fun o ho =>
    (Nat.le_add_right _ _).trans (lowerSurvivor_totalPremium_add_one_le_delayed hn o
      ((mem_lowerSurvivorMultiObservations o).mp ho).2)

theorem globalTotalObservationPremium_exact
    {n : Nat} [NeZero n] (hn : 3 ≤ n) :
    globalTotalObservationPremium n (by omega) =
      (5*n*(n-1))/2 + maxLowerExtractionCost n (by omega) - n + 2 := by
  rw [globalTotalObservationPremium_eq_delayed hn, delayedChainTotalPremiumMaximum_eq n hn]

end RSR2History
