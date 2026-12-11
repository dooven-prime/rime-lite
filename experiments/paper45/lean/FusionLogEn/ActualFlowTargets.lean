import FusionLogEn.IntervalGeometry
import FusionLogEn.TargetPhaseAlignment
import FusionLogReplay.EndpointAlignment

/-! # Common named gap geometry for actual source-ordered endpoints -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay Finset

variable {n r : ℕ} [NeZero n]

private noncomputable def forestOfNamed [NeZero r]
    (p : NamedCyclicPlacement n r (ZMod n))
    (starts : ZMod r → ZMod n) (sizes : ZMod r → ℕ)
    (total : (∑ i, sizes i) = n) : FlowForest n r where
  ports := List.ofFn (fun i => p.position (ZMod.finEquiv r i))
  sizes := List.ofFn (finGaps sizes)
  starts := List.ofFn (fun i => starts (ZMod.finEquiv r i))
  gaps := List.ofFn (finGaps p.toGapFrame.gap)
  hlenP := List.length_ofFn
  hlenS := List.length_ofFn
  hlenT := List.length_ofFn
  hlenG := List.length_ofFn
  hs := NeZero.pos r
  hsumS := by rw [List.sum_ofFn, finGaps_sum, total]
  hsumG := by rw [List.sum_ofFn, finGaps_sum, p.toGapFrame.gap_total]

private theorem named_forest_realizes [NeZero r]
    (p : NamedCyclicPlacement n r (ZMod n))
    (starts : ZMod r → ZMod n) (sizes : ZMod r → ℕ)
    (total : (∑ i, sizes i) = n)
    (blocks : ∀ i, p.block i = cyclicInterval (starts i) (sizes i)) :
    let ff := forestOfNamed p starts sizes total
    RealizesFlowForest p.placed ff ∧ ff.PortsDistinct ∧ ff.GapsMatchPorts := by
  let ff := forestOfNamed p starts sizes total
  have port (i : ℕ) (hi : i < r) :
      ff.portAt i hi = p.position (ZMod.finEquiv r ⟨i, hi⟩) := by
    simp [ff, forestOfNamed, FlowForest.portAt]
  have gap (i : ℕ) (hi : i < r) :
      ff.gapAt i hi = p.toGapFrame.gap (ZMod.finEquiv r ⟨i, hi⟩) := by
    simp [ff, forestOfNamed, FlowForest.gapAt, finGaps]
  have matchPorts : ff.GapsMatchPorts := by
    intro i hi
    have next : ZMod.finEquiv r ⟨(i + 1) % r, ff.succ_lt i hi⟩ =
        ZMod.finEquiv r ⟨i, hi⟩ + 1 := by
      rw [finEquiv_cast, finEquiv_cast, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [port, port, gap, next]
    have h := p.toGapFrame.next_eq (ZMod.finEquiv r ⟨i, hi⟩)
    simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using h
  refine ⟨⟨?_, ?_⟩, ?_, matchPorts⟩
  · intro i hi
    rw [port, p.placed_at, blocks]
    simp [forestOfNamed, FlowForest.startAt, FlowForest.sizeAt, finGaps]
  · intro i hi j hj
    rw [emptyBehind_site_of_match ff matchPorts i hi j, port, ← p.toGapFrame_decode]
    rw [gap] at hj
    simpa only [NamedCyclicPlacement.toGapFrame_position] using
      p.toGapFrame.faithful (ZMod.finEquiv r ⟨i, hi⟩) (j + 1) (by omega) (by omega)
  · intro i j hi hj hne heq
    rw [port, port] at heq
    exact hne (congrArg Fin.val ((ZMod.finEquiv r).injective (p.position_injective heq)))

private theorem named_sizes_sum [NeZero r] (p : NamedCyclicPlacement n r (ZMod n))
    (starts : ZMod r → ZMod n) (sizes : ZMod r → ℕ)
    (blocks : ∀ i, p.block i = cyclicInterval (starts i) (sizes i))
    (bounded : ∀ i, sizes i ≤ n) : (∑ i, sizes i) = n := by
  classical
  have all : Finset.univ.biUnion p.block = (Finset.univ : Finset (ZMod n)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact p.atom_covered a
  have disj : (↑(Finset.univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint p.block :=
    fun i _ j _ ne => p.block_disjoint i j ne
  calc
    (∑ i, sizes i) = ∑ i, (p.block i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [blocks, cyclicInterval_card _ (bounded i)]
    _ = (Finset.univ.biUnion p.block).card := (Finset.card_biUnion disj).symm
    _ = n := by rw [all, Finset.card_univ, ZMod.card]

/-- The common block cycle supplies the same source interval names in both
frames. The target frame is read from its own literal occupied sites. -/
theorem flowTargets_of_same_packets
    (P T : Placement n (Finset (ZMod n)))
    (orderedP : SourceOrdered P) (orderedT : SourceOrdered T)
    (intervals : IntervalChained P) (packets : packetSet P = packetSet T) :
    ∃ source target : FlowTarget n (packetRank T),
      source.placement = P ∧ target.placement = T ∧
        source.forest.SameNamedPackets target.forest := by
  have same : placedBlocks P = placedBlocks T := by
    rw [← packetSet_eq_placedBlocks P orderedP, ← packetSet_eq_placedBlocks T orderedT]
    exact packets
  have rankEq : (placedBlocks P).card = packetRank T := by
    rw [same, ← packetSet_eq_placedBlocks T orderedT]
    rfl
  rw [← rankEq]
  let _ : NeZero (placedBlocks P).card :=
    ⟨Nat.ne_of_gt (sourceOrdered_blocks_card_pos P orderedP)⟩
  obtain ⟨a, b, ha, hb, names⟩ := admit_same_oriented_block_cycle P T
    (sourceOrdered_same_blocks_admit P T orderedP orderedT same)
  have h (i : ZMod (placedBlocks P).card) : IsCyclicInterval (a.block i) :=
    intervals.cyclic _ _ (ha ▸ a.placed_at i)
  choose starts sizes _ bounded blocks using h
  have total := named_sizes_sum a starts sizes blocks bounded
  have blocksB (i : ZMod (placedBlocks P).card) :
      b.block i = cyclicInterval (starts i) (sizes i) := congrFun names.symm i |>.trans (blocks i)
  obtain ⟨realizesA, distinctA, matchA⟩ := named_forest_realizes a starts sizes total blocks
  obtain ⟨realizesB, distinctB, matchB⟩ := named_forest_realizes b starts sizes total blocksB
  exact ⟨⟨a.placed, forestOfNamed a starts sizes total, realizesA, distinctA, matchA⟩,
    ⟨b.placed, forestOfNamed b starts sizes total, realizesB, distinctB, matchB⟩,
    ha, hb, rfl, rfl⟩

private theorem equal_gaps_of_rank_boundary (a b : FlowForest n r)
    (rank : r = 1 ∨ r = n) : a.gaps = b.gaps := by
  rcases rank with h | h
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (a.hlenG.trans h)
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp (b.hlenG.trans h)
    have ha := a.hsumG
    have hb := b.hsumG
    simp only [hx, hy, List.sum_cons, List.sum_nil, add_zero] at ha hb
    rw [hx, hy, ha.trans hb.symm]
  · have ha : a.gaps.sum = 0 := by rw [a.hsumG, h, Nat.sub_self]
    have hb : b.gaps.sum = 0 := by rw [b.hsumG, h, Nat.sub_self]
    apply List.ext_getElem (a.hlenG.trans b.hlenG.symm)
    intro i hi hj
    have xa := List.le_sum_of_mem (List.getElem_mem hi)
    have xb := List.le_sum_of_mem (List.getElem_mem hj)
    omega

/-- Recover the entire target on a fusion-free schedule with the sharp
finishing budget. At either rank boundary only phase alignment is needed. -/
theorem finish_actual_endpoint (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (T : Placement n (Finset (ZMod n)))
    (orderedP : SourceOrdered s.placed) (orderedT : SourceOrdered T)
    (intervals : IntervalChained s.placed) (packets : packetSet s.placed = packetSet T)
    (anchor : s.placed 0 ≠ none) :
    ∃ σ : FlowFinishSchedule n,
      (run F s σ.word).placed = T ∧ completeFusionLog F s σ.word = [] ∧
      FlowFinishBudget n (packetRank T) σ ∧
      (packetRank T = 1 ∨ packetRank T = n → σ.word.length ≤ n - 1) ∧
      (∀ r ∈ σ.rides, r.f ≤ n - packetRank T) := by
  obtain ⟨source, target, hs, ht, names⟩ :=
    flowTargets_of_same_packets s.placed T orderedP orderedT intervals packets
  have hR : RealizesFlowForest s.placed source.forest := hs ▸ source.realizes
  by_cases boundary : packetRank T = 1 ∨ packetRank T = n
  · obtain ⟨σ, endpoint, free, budget, cost, empty⟩ :=
      target.finish_of_equal_gaps F s source.forest hR source.gapsMatchPorts names
        (equal_gaps_of_rank_boundary source.forest target.forest boundary)
    exact ⟨σ, endpoint.trans ht, free, budget, fun _ => cost, by simp [empty]⟩
  · have hp := source.forest.hs
    have hr : 2 ≤ packetRank T := by omega
    obtain ⟨σ, endpoint, free, budget, cap⟩ :=
      target.finish_of_zero_occupied hn hr F s source.forest names hR
        source.portsDistinct source.gapsMatchPorts anchor
    exact ⟨σ, endpoint.trans ht, free, budget, fun h => (boundary h).elim, cap⟩

end FusionLogEn
