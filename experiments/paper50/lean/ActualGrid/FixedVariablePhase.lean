import ActualGrid.CurrentCircleEvents

/-!
# Variable-boundary phase of the fixed-survivor schedule

If a schedule first deletes pairwise separated ordinary boundaries, each
corresponding event is the ordered singleton fusion at that boundary. This
module proves the whole variable prefix at once, while leaving the sentinel
suffix untouched.
-/

namespace ComposableWitnessGeometry.FixedVariablePhase

open FusionLogEnumeration HistoryContextAlgebra RegisteredAbsorptionChains
  ComposableWitnessGeometry.CurrentCircleEvents
  ComposableWitnessGeometry.RankFourFiltering

variable {n : ℕ} [NeZero n]

/-- The edge and its two neighboring cut edges are all still present. -/
structure LiveCutEdge (C : MarkedCircle (ZMod n)) (edge : Fin n) : Prop where
  ordinary : edge.val < n - 1
  edge_mem : (edge.val : ZMod n) ∈ C.boundaries
  incoming : edge.val = 0 ∨ (((edge.val - 1 : ℕ) : ZMod n) ∈ C.boundaries)
  outgoing : edge.val + 1 = n - 1 ∨ (((edge.val + 1 : ℕ) : ZMod n) ∈ C.boundaries)

/-- Deleting `first` cannot remove either neighboring cut of `later`. -/
def SeparatedCutEdges (first later : Fin n) : Prop :=
  (first.val : ZMod n) ≠ ((later.val - 1 : ℕ) : ZMod n) ∧
  (first.val : ZMod n) ≠ ((later.val + 1 : ℕ) : ZMod n)

omit [NeZero n] in
private theorem natCast_fin_zmod_injective {i j : Fin n}
    (h : (i.val : ZMod n) = (j.val : ZMod n)) : i = j := by
  apply Fin.ext
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
  exact hval

omit [NeZero n] in
private theorem natCast_zmod_injective_of_lt {a b : ℕ}
    (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hval

private theorem separated_of_even
    {first later : Fin n}
    (laterOrdinary : later.val < n - 1)
    (distinct : first ≠ later)
    (firstEven : Even first.val) (laterEven : Even later.val) :
    SeparatedCutEdges first later := by
  constructor
  · intro h
    have heq := natCast_zmod_injective_of_lt first.isLt
      (by omega : later.val - 1 < n) h
    simp only [Even] at firstEven laterEven
    rcases firstEven with ⟨a, ha⟩
    rcases laterEven with ⟨b, hb⟩
    by_cases hzero : later.val = 0
    · have hfirst : first.val = 0 := by simpa [hzero] using heq
      exact distinct (Fin.ext (hfirst.trans hzero.symm))
    · have hstep : first.val + 1 = later.val := by omega
      omega
  · intro h
    have heq := natCast_zmod_injective_of_lt first.isLt
      (by omega : later.val + 1 < n) h
    simp only [Even] at firstEven laterEven
    rcases firstEven with ⟨a, ha⟩
    rcases laterEven with ⟨b, hb⟩
    omega

private theorem singleton_live_cut_edge
    (edge : Fin n) (ordinary : edge.val < n - 1) :
    LiveCutEdge (singletonCircle n) edge := by
  refine ⟨ordinary, ActualSurvivorCut.singleton_boundary_mem _, ?_, ?_⟩
  · by_cases hzero : edge.val = 0
    · exact Or.inl hzero
    · right
      exact ActualSurvivorCut.singleton_boundary_mem _
  · by_cases hlast : edge.val + 1 = n - 1
    · exact Or.inl hlast
    · right
      exact ActualSurvivorCut.singleton_boundary_mem _

omit [NeZero n] in
private theorem boundaryIndex_eq_of_deleted
    {C : MarkedCircle (ZMod n)} {i : Fin C.rank} {edge : Fin n}
    (hr : 2 ≤ C.rank) (hdeleted : C.deleted i hr = (edge.val : ZMod n)) :
    i = C.boundaryEquiv.symm ⟨(edge.val : ZMod n), by
      rw [← hdeleted]
      exact C.deleted_mem i hr⟩ := by
  apply C.boundaryEquiv.injective
  apply Subtype.ext
  have hmem : (edge.val : ZMod n) ∈ C.boundaries := by
    rw [← hdeleted]
    exact C.deleted_mem i hr
  change C.packets[i].boundary =
    (C.boundaryEquiv (C.boundaryEquiv.symm ⟨(edge.val : ZMod n), hmem⟩)).val
  rw [C.boundaryEquiv.apply_symm_apply]
  rw [← C.deleted_eq_get]
  exact hdeleted

/-- The complete record list over a variable-boundary prefix is exactly the
ordered singleton-boundary record list. The suffix may contain arbitrary
later contractions, provided the schedule ends at rank one. -/
theorem records_variable_phase
    {C : MarkedCircle (ZMod n)}
    (edges : List (Fin n)) (suffix : List (ZMod n))
    {d : ℕ} (path : Schedule C d)
    (length_eq : d = edges.length + suffix.length)
    (deletions_eq : path.deletions =
      edges.map (fun edge => (edge.val : ZMod n)) ++ suffix)
    (terminal_rank : path.terminalCircle.rank = 1)
    (survivor_live : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll)
    (live : ∀ edge, edge ∈ edges → LiveCutEdge C edge)
    (nodup : edges.Nodup)
    (separated : ∀ first, first ∈ edges → ∀ later, later ∈ edges →
      first ≠ later → SeparatedCutEdges first later)
    (hn : 2 ≤ n) (suffix_nonempty : suffix ≠ []) :
    path.records.take edges.length =
      edges.map (fun edge => singletonBoundaryRecord (edge.val : ZMod n)) := by
  induction edges generalizing C d path with
  | nil => simp
  | cons edge rest ih =>
      cases path with
      | stop C =>
          simp only [List.length_cons] at length_eq
          have hsuffix := List.length_pos_iff.mpr suffix_nonempty
          omega
      | @step C tailLength hr i tail =>
          have hlength : tailLength + 1 = (rest.length + 1) + suffix.length := by
            simpa only [List.length_cons] using length_eq
          have hdeletions : C.deleted i hr :: tail.deletions =
              ((edge.val : ZMod n) :: rest.map (fun e => (e.val : ZMod n))) ++ suffix := by
            simpa only [Schedule.deletions, List.map_cons] using deletions_eq
          have hdeletions' : C.deleted i hr :: tail.deletions =
              (edge.val : ZMod n) :: (rest.map (fun e => (e.val : ZMod n)) ++ suffix) := by
            simpa only [List.cons_append] using hdeletions
          have hhead : C.deleted i hr = (edge.val : ZMod n) :=
            (List.cons.inj hdeletions').1
          have htail_deletions : tail.deletions =
              rest.map (fun e => (e.val : ZMod n)) ++ suffix :=
            (List.cons.inj hdeletions').2
          have htail_length : tailLength = rest.length + suffix.length := by omega
          have htail_terminal : tail.terminalCircle.rank = 1 := by
            simpa only [Schedule.terminalCircle] using terminal_rank
          have hcurrent_rank : 3 ≤ C.rank := by
            have htail_rank := tail.terminalCircle_rank
            rw [htail_terminal] at htail_rank
            have hcontract_rank := C.rank_contract i hr
            have hC_rank : C.rank = tailLength + 2 := by omega
            rw [htail_length] at hC_rank
            have hsuffix : 1 ≤ suffix.length := List.length_pos_iff.mpr suffix_nonempty
            omega
          have current_live := live edge (by simp)
          have hinv := inv.contract i hr hcurrent_rank
          have hsurvivor_tail :
              ((n - 1 : ℕ) : ZMod n) ∈ (C.contract i hr).boundaries := by
            rw [C.boundaries_contract, hhead]
            apply Finset.mem_erase.mpr
            refine ⟨?_, survivor_live⟩
            intro heq
            let survivorIndex : Fin n := ⟨n - 1, by omega⟩
            have hcast : (survivorIndex.val : ZMod n) = (edge.val : ZMod n) := by
              simpa [survivorIndex] using heq
            have hindices := natCast_fin_zmod_injective hcast
            have hvals : n - 1 = edge.val := by
              simpa [survivorIndex] using congrArg Fin.val hindices
            exact (Nat.ne_of_lt current_live.ordinary) hvals.symm
          have hcover_tail := C.coversAll_contract i hr covers
          have live_tail : ∀ later, later ∈ rest →
              LiveCutEdge (C.contract i hr) later := by
            intro later hlater
            have hlater_mem : later ∈ edge :: rest := by simp [hlater]
            have hlater_live := live later hlater_mem
            have hne : edge ≠ later := by
              intro heq
              subst later
              exact (List.nodup_cons.mp nodup).1 hlater
            have hdeleted_edge :
                (C.deleted i hr) = (edge.val : ZMod n) := hhead
            have hboundary_after (boundary : ZMod n)
                (hboundary : boundary ∈ C.boundaries)
                (hne : boundary ≠ (edge.val : ZMod n)) :
                boundary ∈ (C.contract i hr).boundaries := by
              rw [C.boundaries_contract, hdeleted_edge]
              exact Finset.mem_erase.mpr ⟨hne, hboundary⟩
            refine ⟨hlater_live.ordinary,
              hboundary_after _ hlater_live.edge_mem ?_, ?_, ?_⟩
            · intro heq
              exact hne (natCast_fin_zmod_injective heq).symm
            · rcases hlater_live.incoming with hzero | hboundary
              · exact Or.inl hzero
              · right
                apply hboundary_after _ hboundary
                intro heq
                have hsep := separated edge (by simp) later hlater_mem hne
                exact hsep.1 heq.symm
            · rcases hlater_live.outgoing with hlast | hboundary
              · exact Or.inl hlast
              · right
                apply hboundary_after _ hboundary
                intro heq
                have hsep := separated edge (by simp) later hlater_mem hne
                exact hsep.2 heq.symm
          have hseparated_tail : ∀ first, first ∈ rest → ∀ later, later ∈ rest →
              first ≠ later → SeparatedCutEdges first later := by
            intro first hfirst later hlater hne
            exact separated first (by simp [hfirst]) later (by simp [hlater]) hne
          have hsurvivor_current :
              ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries := survivor_live
          have hincoming : edge.val = 0 ∨
              (((edge.val - 1 : ℕ) : ZMod n) ∈ C.boundaries) := current_live.incoming
          have houtgoing : edge.val + 1 = n - 1 ∨
              (((edge.val + 1 : ℕ) : ZMod n) ∈ C.boundaries) := current_live.outgoing
          have hactual_event : C.event i hr =
              singletonBoundaryRecord (edge.val : ZMod n) := by
            have hi : i = C.boundaryEquiv.symm
                ⟨(edge.val : ZMod n), current_live.edge_mem⟩ :=
              boundaryIndex_eq_of_deleted hr hhead
            rw [hi]
            exact event_eq_singletonBoundary_of_live_neighbors C hr hsurvivor_current
              hn inv covers edge current_live.ordinary current_live.edge_mem
              hincoming houtgoing
          have htail_result := ih (C := C.contract i hr) (d := tailLength)
            tail htail_length htail_deletions htail_terminal hsurvivor_tail hinv hcover_tail
            live_tail (List.nodup_cons.mp nodup).2 hseparated_tail
          have htake : (Schedule.step hr i tail).records.take (edge :: rest).length =
              C.event i hr :: tail.records.take rest.length := by
            simp only [Schedule.records, List.length_cons, List.take_succ_cons]
          rw [htake, hactual_event, htail_result]
          simp only [List.map_cons]

/-- Filtering the actual variable-phase records is the same as filtering the
singleton-boundary records indexed by the scheduled variable edges. -/
theorem filtered_records_variable_phase
    {C : MarkedCircle (ZMod n)}
    (edges : List (Fin n)) (suffix : List (ZMod n))
    {d : ℕ} (path : Schedule C d)
    (length_eq : d = edges.length + suffix.length)
    (deletions_eq : path.deletions =
      edges.map (fun edge => (edge.val : ZMod n)) ++ suffix)
    (terminal_rank : path.terminalCircle.rank = 1)
    (survivor_live : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll)
    (live : ∀ edge, edge ∈ edges → LiveCutEdge C edge)
    (nodup : edges.Nodup)
    (separated : ∀ first, first ∈ edges → ∀ later, later ∈ edges →
      first ≠ later → SeparatedCutEdges first later)
    (hn : 2 ≤ n) (suffix_nonempty : suffix ≠ [])
    (filterRecord : FusionRecord (ZMod n) → Option β) :
    (path.records.take edges.length).filterMap filterRecord =
      ((edges.map (fun edge => singletonBoundaryRecord (edge.val : ZMod n))).filterMap
        filterRecord) := by
  rw [records_variable_phase edges suffix path length_eq deletions_eq terminal_rank
    survivor_live inv covers live nodup separated hn suffix_nonempty]

/-- In a variable phase, if only two selected boundary records survive the
prefix filter, they appear in the same order as their scheduled deletions. -/
theorem filtered_records_variable_phase_two_selected
    {C : MarkedCircle (ZMod n)}
    (edges : List (Fin n)) (suffix : List (ZMod n))
    {d : ℕ} (path : Schedule C d)
    (length_eq : d = edges.length + suffix.length)
    (deletions_eq : path.deletions =
      edges.map (fun edge => (edge.val : ZMod n)) ++ suffix)
    (terminal_rank : path.terminalCircle.rank = 1)
    (survivor_live : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll)
    (live : ∀ edge, edge ∈ edges → LiveCutEdge C edge)
    (nodup : edges.Nodup)
    (separated : ∀ first, first ∈ edges → ∀ later, later ∈ edges →
      first ≠ later → SeparatedCutEdges first later)
    (hn : 2 ≤ n) (suffix_nonempty : suffix ≠ [])
    (before middle after : List (Fin n)) (a b : Fin n)
    (first second : FusionRecord (ZMod n))
    (M : ZMod n → ZMod n)
    (edges_eq : edges = before ++ [a] ++ middle ++ [b] ++ after)
    (ha : (filteredRecord (sourceFiber M)
      (singletonBoundaryRecord (a.val : ZMod n))) = some first)
    (hb : (filteredRecord (sourceFiber M)
      (singletonBoundaryRecord (b.val : ZMod n))) = some second)
    (hbefore : before.filterMap (fun edge =>
      filteredRecord (sourceFiber M) (singletonBoundaryRecord (edge.val : ZMod n))) = [])
    (hmiddle : middle.filterMap (fun edge =>
      filteredRecord (sourceFiber M) (singletonBoundaryRecord (edge.val : ZMod n))) = [])
    (hafter : after.filterMap (fun edge =>
      filteredRecord (sourceFiber M) (singletonBoundaryRecord (edge.val : ZMod n))) = []) :
    (path.records.take edges.length).filterMap (filteredRecord (sourceFiber M)) =
      [first, second] := by
  rw [filtered_records_variable_phase edges suffix path length_eq deletions_eq
    terminal_rank survivor_live inv covers live nodup separated hn suffix_nonempty]
  rw [edges_eq]
  let f : Fin n → Option (FusionRecord (ZMod n)) := fun edge =>
    filteredRecord (sourceFiber M) (singletonBoundaryRecord (edge.val : ZMod n))
  have hfiltered := RankFourFiltering.filterMap_two_selected_in_order
    f before middle after a b first second (by simpa [f] using ha)
    (by simpa [f] using hb) (by simpa [f] using hbefore)
    (by simpa [f] using hmiddle) (by simpa [f] using hafter)
  rw [List.filterMap_map]
  simpa only [f, Function.comp_apply] using hfiltered

/-- Specialization to a deletion prefix of pairwise separated even
boundaries in the fixed cut at `e_(n-1)`. The schedule and exact deletion
order are supplied by the caller. -/
theorem records_even_variable_phase
    (hn : 4 ≤ n) (edges : List (Fin n)) (suffix : List (ZMod n))
    {d : ℕ} (path : Schedule (singletonCircle n) d)
    (length_eq : d = edges.length + suffix.length)
    (deletions_eq : path.deletions =
      edges.map (fun edge => (edge.val : ZMod n)) ++ suffix)
    (terminal_rank : path.terminalCircle.rank = 1)
    (ordinary : ∀ edge, edge ∈ edges → edge.val < n - 1)
    (even : ∀ edge, edge ∈ edges → Even edge.val)
    (nodup : edges.Nodup) (suffix_nonempty : suffix ≠ []) :
    path.records.take edges.length =
      edges.map (fun edge => singletonBoundaryRecord (edge.val : ZMod n)) := by
  have hseparated : ∀ first, first ∈ edges → ∀ later, later ∈ edges →
      first ≠ later → SeparatedCutEdges first later := by
    intro first hfirst later hlater hne
    exact separated_of_even (ordinary later hlater)
      hne (even first hfirst) (even later hlater)
  exact records_variable_phase edges suffix path length_eq deletions_eq terminal_rank
    (ActualSurvivorCut.singleton_boundary_mem _) (MarkedCircle.boundarySuccessorInvariant_initial
      (singletonCircle n)) (ActualSurvivorCut.singletonCircle_coversAll)
    (fun edge hedge => singleton_live_cut_edge edge (ordinary edge hedge))
    nodup hseparated (by omega) suffix_nonempty

end ComposableWitnessGeometry.FixedVariablePhase

#print axioms ComposableWitnessGeometry.FixedVariablePhase.records_variable_phase
#print axioms ComposableWitnessGeometry.FixedVariablePhase.filtered_records_variable_phase
#print axioms ComposableWitnessGeometry.FixedVariablePhase.filtered_records_variable_phase_two_selected
#print axioms ComposableWitnessGeometry.FixedVariablePhase.records_even_variable_phase
