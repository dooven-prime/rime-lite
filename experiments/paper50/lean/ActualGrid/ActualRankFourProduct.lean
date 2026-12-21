import ActualGrid.ScheduleEventSplit
import QuotientCounting

/-!
# Fixed witness products at rank four

The selected variable records and sentinel are read from one schedule.
The actual rank ledger determines the length of its full filtered log.
-/

namespace ComposableWitnessGeometry.ActualRankFourProduct

open FusionLogEnumeration HistoryContextAlgebra RegisteredAbsorptionChains
  FusionLogSchedule FusionLogReplay
open FusionLogInterpretation
open FixedWitnessSchedule FixedVariablePhase RankFourFiltering ScheduleEventSplit
open scoped List

variable {n : ℕ} [NeZero n]

/-- A singleton schedule has an actual raw word with the same complete log. -/
theorem exists_word_of_schedule (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {d : ℕ} (path : Schedule (singletonCircle n) d) :
    ∃ w : Word, (summarize F w).history = path.records := by
  let start := singletonXLVStart n
  let admissible := schedule_admissible_of_literalStart start path
  let reference := fixedScheduleTerminalReference start path admissible hn
  let target := FusionLogInterpretation.expandPlacement (siteLabels start.initial) reference.placed
  obtain ⟨w, hlog, _⟩ :=
    realize_admissible_schedule F start.execution path.records target hn start.occupied_nonempty
      admissible ⟨reference.placed, ⟨reference.ordered, reference.packets⟩, rfl⟩
  exact ⟨w, hlog⟩

/-- An actual word realizing a complete schedule is terminal in XLVIII's
summary, regardless of its final site. -/
theorem isConstant_of_schedule_rank_one (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {d : ℕ} (path : Schedule (singletonCircle n) d)
    (hterminal : path.terminalCircle.rank = 1)
    (w : Word) (hlog : (summarize F w).history = path.records) :
    IsConstant (summarize F w).position := by
  apply (isConstant_iff_rank_one _).mpr
  have hword := actual_summary_rank_add_length F w hn
  have hpath := path.terminalCircle_rank
  rw [hlog, path.records_length] at hword
  rw [hterminal, singletonCircle_rank] at hpath
  change summaryRank (summarize F w) = 1
  omega

/-- The filtered length is the rank drop of the actual concatenation. -/
theorem schedule_filterMap_length_of_rank_four
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (prefixWord : Word)
    (hrank : summaryRank (summarize F prefixWord) = 4)
    {d : ℕ} (path : Schedule (singletonCircle n) d)
    (hterminal : path.terminalCircle.rank = 1) :
    (path.records.filterMap
      (filteredRecord (sourceFiber (summarize F prefixWord).position))).length = 3 := by
  obtain ⟨suffixWord, hsuffix⟩ := exists_word_of_schedule F hn path
  have hconstant := isConstant_of_schedule_rank_one F hn path hterminal suffixWord hsuffix
  have hproduct : IsConstant (summarize F (prefixWord ++ suffixWord)).position := by
    rw [summarize_append F prefixWord suffixWord (by omega)]
    exact fun a b => hconstant ((summarize F prefixWord).position a)
      ((summarize F prefixWord).position b)
  have hfinalRank : summaryRank (summarize F (prefixWord ++ suffixWord)) = 1 :=
    (isConstant_iff_rank_one _).mp hproduct
  have hprefixCost := actual_summary_rank_add_length F prefixWord hn
  have hproductCost := actual_summary_rank_add_length F (prefixWord ++ suffixWord) hn
  rw [hrank] at hprefixCost
  rw [prefix_history F prefixWord suffixWord (by omega), hsuffix,
    List.length_append, hfinalRank] at hproductCost
  omega

/-- The four marked sites lie in increasing order in the last-survivor cut.
The indices name, in order, the two sites of each marked pair. -/
def markedSiteNat (hn : 4 ≤ n)
    (u v : Fin (variableCount (n := n))) (i : Fin 4) : ℕ :=
  ![(variableBoundary u hn).val, (variableBoundary u hn).val + 1,
    (variableBoundary v hn).val, (variableBoundary v hn).val + 1] i

omit [NeZero n] in
theorem markedSiteNat_lt (hn : 4 ≤ n) (u v : Fin (variableCount (n := n)))
    (i : Fin 4) : markedSiteNat hn u v i < n := by
  let : NeZero n := ⟨by omega⟩
  have hu := variableBoundary_lt_survivor hn u
  have hv := variableBoundary_lt_survivor hn v
  fin_cases i <;> simp [markedSiteNat] <;> omega

omit [NeZero n] in
theorem markedSiteNat_strictMono (hn : 4 ≤ n)
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val) :
    StrictMono (markedSiteNat hn u v) := by
  have huv' : (variableBoundary u hn).val + 1 < (variableBoundary v hn).val := by
    simp only [variableBoundary]
    omega
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [markedSiteNat] <;> omega

def markedSite (hn : 4 ≤ n) (u v : Fin (variableCount (n := n))) (i : Fin 4) :
    ZMod n :=
  (markedSiteNat hn u v i : ℕ)

omit [NeZero n] in
theorem markedSite_injective (hn : 4 ≤ n)
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val) :
    Function.Injective (markedSite hn u v) := by
  intro i j h
  have hval := congrArg ZMod.val h
  simp only [markedSite, ZMod.val_natCast_of_lt (markedSiteNat_lt hn u v _)] at hval
  exact (markedSiteNat_strictMono hn huv).injective hval

def fusion (left right : Finset (ZMod n)) : FusionRecord (ZMod n) :=
  ⟨left, right, left ∪ right⟩

/-- Common ordered output records for any two marked pairs with these fibres. -/
def comparisonLog (packets : Fin 4 → Finset (ZMod n)) (uFirst : Bool) : Log n :=
  let first := fusion (packets 0) (packets 1)
  let second := fusion (packets 2) (packets 3)
  let last := fusion first.result second.result
  if uFirst then [first, second, last] else [second, first, last]

private theorem fixedWitness_variable_records
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n)
    (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length)
    (hpath : path.deletions = fixedWitnessDeletions π hn)
    (hterminal : path.terminalCircle.rank = 1) :
    path.records.take (variablePrefix π hn).length =
      (variablePrefix π hn).map (fun e => singletonBoundaryRecord (e.val : ZMod n)) := by
  let suffix := (sentinelSuffix hn).map (fun e => (e.val : ZMod n))
  refine records_even_variable_phase hn (variablePrefix π hn) suffix path
    ?_ ?_ hterminal ?_ ?_ ?_ ?_
  · simp [suffix, fixedWitnessDeletions, fixedWitnessEdges]
  · simpa [suffix, fixedWitnessDeletions, fixedWitnessEdges] using hpath
  · exact fun _ he => ((mem_variablePrefix_iff π hn).mp he).2
  · exact fun _ he => ((mem_variablePrefix_iff π hn).mp he).1
  · exact (List.nodup_append.mp (fixedWitnessEdges_nodup π hn)).1
  · apply List.length_pos_iff.mp
    simpa [suffix, sentinelSuffix, sentinelCount] using (show 0 < (n - 1) / 2 by omega)

private theorem pair_sublist_of_getElem {α : Type*} {l : List α}
    {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    [l[i]'(hij.trans hj), l[j]] <+ l := by
  have hi := hij.trans hj
  have hj' : j - (i + 1) < (l.drop (i + 1)).length := by
    rw [List.length_drop]
    omega
  have hmem : l[j] ∈ l.drop (i + 1) := by
    have h := List.getElem_mem (l := l.drop (i + 1)) hj'
    rw [List.getElem_drop] at h
    simpa only [show i + 1 + (j - (i + 1)) = j by omega] using h
  exact ((List.singleton_sublist.mpr hmem).cons_cons l[i]).trans
    (by rw [← List.drop_eq_getElem_cons hi]; exact List.drop_sublist _ _)

omit [NeZero n] in
private theorem selected_variable_sublist
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n)
    (u v : Fin (variableCount (n := n))) (huv : π.symm u < π.symm v) :
    [variableBoundary u hn, variableBoundary v hn] <+ variablePrefix π hn := by
  have hv : (π.symm v).val < (variablePrefix π hn).length := by
    simpa only [variablePrefix, List.length_ofFn] using (π.symm v).isLt
  simpa only [variablePrefix, List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply] using
    pair_sublist_of_getElem (l := variablePrefix π hn) huv hv

/-- The fixed schedule's entire filtered log, read using an actual rank-four
prefix. The only surviving sentinel is identified within this same schedule. -/
theorem fixedWitness_filterMap_eq
    (F : Finset (ZMod n)) (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length)
    (hpath : path.deletions = fixedWitnessDeletions π hn)
    (hterminal : path.terminalCircle.rank = 1)
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val)
    (prefixWord : Word) (hrank : summaryRank (summarize F prefixWord) = 4)
    (packets : Fin 4 → Finset (ZMod n))
    (hne : ∀ i, (packets i).Nonempty)
    (hfibre : ∀ i, sourceFiber (summarize F prefixWord).position (markedSite hn u v i) =
      packets i)
    (himage : ∀ x, ∃ i, (summarize F prefixWord).position x = markedSite hn u v i) :
    path.records.filterMap (filteredRecord (sourceFiber (summarize F prefixWord).position)) =
      comparisonLog packets (decide (π.symm u < π.symm v)) := by
  let M := (summarize F prefixWord).position
  let f := filteredRecord (sourceFiber M)
  let first := fusion (packets 0) (packets 1)
  let second := fusion (packets 2) (packets 3)
  let last := fusion first.result second.result
  have h0 : sourceFiber M ((variableBoundary u hn).val : ZMod n) = packets 0 :=
    hfibre 0
  have h1 : sourceFiber M (((variableBoundary u hn).val + 1 : ℕ) : ZMod n) =
      packets 1 := hfibre 1
  have h2 : sourceFiber M ((variableBoundary v hn).val : ZMod n) = packets 2 :=
    hfibre 2
  have h3 : sourceFiber M (((variableBoundary v hn).val + 1 : ℕ) : ZMod n) =
      packets 3 := hfibre 3
  have himage' (x : ZMod n) :
      M x = ((variableBoundary u hn).val : ZMod n) ∨
      M x = (((variableBoundary u hn).val + 1 : ℕ) : ZMod n) ∨
      M x = ((variableBoundary v hn).val : ZMod n) ∨
      M x = (((variableBoundary v hn).val + 1 : ℕ) : ZMod n) := by
    obtain ⟨i, hi⟩ := himage x
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  obtain ⟨C, hr, i, hmem, _, _, hsentinel⟩ :=
    fixedWitness_selected_sentinel_filtered_record_on_path π huv hn M
      (by rw [h0, h1]; exact (hne 0).mono Finset.subset_union_left)
      (by rw [h2, h3]; exact (hne 2).mono Finset.subset_union_left)
      himage' path hpath hterminal
  rw [h0, h1, h2, h3] at hsentinel
  have hlast : last ∈ (path.records.drop (variablePrefix π hn).length).filterMap f :=
    List.mem_filterMap.mpr ⟨C.event i hr, hmem, hsentinel⟩
  have hab : f (singletonBoundaryRecord ((variableBoundary u hn).val : ZMod n)) =
      some first :=
    filteredRecord_singletonBoundary M _ _ _ h0
      (by simpa only [Nat.cast_add, Nat.cast_one] using h1) (hne 0) (hne 1)
  have hcd : f (singletonBoundaryRecord ((variableBoundary v hn).val : ZMod n)) =
      some second :=
    filteredRecord_singletonBoundary M _ _ _ h2
      (by simpa only [Nat.cast_add, Nat.cast_one] using h3) (hne 2) (hne 3)
  have hrecords := fixedWitness_variable_records π hn path hpath hterminal
  have hlength := schedule_filterMap_length_of_rank_four F (by omega) prefixWord hrank
    path hterminal
  have hsplit :
      (path.records.take (variablePrefix π hn).length).filterMap f ++
        (path.records.drop (variablePrefix π hn).length).filterMap f =
        path.records.filterMap f := by
    rw [← List.filterMap_append, List.take_append_drop]
  have hneOrder : π.symm u ≠ π.symm v :=
    fun h => (Nat.ne_of_lt huv) (congrArg Fin.val (π.symm.injective h))
  rcases lt_or_gt_of_ne hneOrder with horder | horder
  · have hsub := (selected_variable_sublist π hn u v horder).map
      (fun e => singletonBoundaryRecord (e.val : ZMod n))
    have hprefix : [first, second] <+
        (path.records.take (variablePrefix π hn).length).filterMap f := by
      rw [hrecords]
      simpa only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
        hab, hcd] using hsub.filterMap f
    obtain ⟨hvariablePhase, hsentinelPhase⟩ :=
      filterMap_phases_of_three_records f path.records (variablePrefix π hn).length
        first second last hprefix hlast hlength
    rw [← hsplit, hvariablePhase, hsentinelPhase]
    simp [comparisonLog, first, second, last, fusion, horder]
  · have hsub := (selected_variable_sublist π hn v u horder).map
      (fun e => singletonBoundaryRecord (e.val : ZMod n))
    have hprefix : [second, first] <+
        (path.records.take (variablePrefix π hn).length).filterMap f := by
      rw [hrecords]
      simpa only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
        hab, hcd] using hsub.filterMap f
    obtain ⟨hvariablePhase, hsentinelPhase⟩ :=
      filterMap_phases_of_three_records f path.records (variablePrefix π hn).length
        second first last hprefix hlast hlength
    rw [← hsplit, hvariablePhase, hsentinelPhase]
    simp [comparisonLog, first, second, last, fusion, not_lt_of_gt horder]

/-- Both cases compute literal equality in the frozen minimal summary type. -/
theorem fixedWitness_product_eq
    (F : Finset (ZMod n)) (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length)
    (hpath : path.deletions = fixedWitnessDeletions π hn)
    (hterminal : path.terminalCircle.rank = 1)
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val)
    (prefixWord : Word) (hrank : summaryRank (summarize F prefixWord) = 4)
    (packets : Fin 4 → Finset (ZMod n))
    (hne : ∀ i, (packets i).Nonempty)
    (hfibre : ∀ i, sourceFiber (summarize F prefixWord).position (markedSite hn u v i) =
      packets i)
    (himage : ∀ x, ∃ i, (summarize F prefixWord).position x = markedSite hn u v i) :
    (minimize (summarize F prefixWord)).mul (.terminal path.records) =
      .terminal ((summarize F prefixWord).history ++
        comparisonLog packets (decide (π.symm u < π.symm v))) := by
  classical
  have hvisible : ¬ IsConstant (summarize F prefixWord).position := by
    intro h
    have hone : summaryRank (summarize F prefixWord) = 1 :=
      (isConstant_iff_rank_one _).mp h
    omega
  simp only [minimize, hvisible, if_false, MinimalSummary.mul]
  rw [fixedWitness_filterMap_eq F hn π path hpath hterminal huv prefixWord hrank
    packets hne hfibre himage]

end ComposableWitnessGeometry.ActualRankFourProduct

#print axioms ComposableWitnessGeometry.ActualRankFourProduct.exists_word_of_schedule
#print axioms ComposableWitnessGeometry.ActualRankFourProduct.fixedWitness_filterMap_eq
#print axioms ComposableWitnessGeometry.ActualRankFourProduct.fixedWitness_product_eq
