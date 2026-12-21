import ActualGrid.ActualSurvivorCut

/-!
# Rank-four filtering primitives

These lemmas isolate the short `filterMap` calculation used by the fixed
survivor rank-four argument. The remaining schedule adapter must establish
that the selected actual records have these singleton and interval fields.
-/

namespace ComposableWitnessGeometry.RankFourFiltering

open RegisteredAbsorptionChains FusionLogInterpretation HistoryContextAlgebra
open scoped List

variable {n : ℕ} [NeZero n]

/-- The singleton-source record for deleting boundary `edge`. -/
def singletonBoundaryRecord (edge : ZMod n) : FusionRecord (ZMod n) :=
  ⟨{edge}, {edge + 1}, {edge} ∪ {edge + 1}⟩

private theorem fusionRecord_ext {α : Type*} [DecidableEq α]
    {a b : FusionRecord α}
    (hleft : a.left = b.left) (hright : a.right = b.right)
    (hresult : a.result = b.result) : a = b := by
  cases a with
  | mk al ar au =>
    cases b with
    | mk bl br bu =>
      simp_all

theorem expandBlock_sourceFiber_singleton (M : ZMod n → ZMod n)
    (site : ZMod n) :
    expandBlock (sourceFiber M) {site} = sourceFiber M site := by
  ext atom
  simp [expandBlock]

theorem filteredRecord_singletonBoundary
    (M : ZMod n → ZMod n) (edge : ZMod n)
    (left right : Finset (ZMod n))
    (hleft : sourceFiber M edge = left)
    (hright : sourceFiber M (edge + 1) = right)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty) :
    filteredRecord (sourceFiber M) (singletonBoundaryRecord edge) =
      some ⟨left, right, left ∪ right⟩ := by
  have hL : expandBlock (sourceFiber M) {edge} = left := by
    rw [expandBlock_sourceFiber_singleton, hleft]
  have hR : expandBlock (sourceFiber M) {edge + 1} = right := by
    rw [expandBlock_sourceFiber_singleton, hright]
  have hUnion : expandBlock (sourceFiber M) ({edge} ∪ {edge + 1}) = left ∪ right := by
    rw [expandBlock_union, hL, hR]
  have hrecord :
      expandRecord (sourceFiber M) (singletonBoundaryRecord edge) =
        ⟨left, right, left ∪ right⟩ := by
    apply fusionRecord_ext
    · exact hL
    · exact hR
    · exact hUnion
  have hrecord' :
      expandRecord (sourceFiber M)
          ⟨{edge}, {edge + 1}, {edge} ∪ {edge + 1}⟩ =
        ⟨left, right, left ∪ right⟩ := by
    simpa [singletonBoundaryRecord] using hrecord
  unfold filteredRecord singletonBoundaryRecord
  rw [hL, hR]
  rw [hrecord']
  simp [leftNonempty.ne_empty, rightNonempty.ne_empty]

theorem filteredRecord_singletonBoundary_eq_none_of_empty_left
    (M : ZMod n → ZMod n) (edge : ZMod n)
    (hleft : sourceFiber M edge = ∅) :
    filteredRecord (sourceFiber M) (singletonBoundaryRecord edge) = none := by
  unfold filteredRecord singletonBoundaryRecord
  rw [expandBlock_sourceFiber_singleton, expandBlock_sourceFiber_singleton, hleft]
  simp

theorem filteredRecord_singletonBoundary_eq_none_of_empty_right
    (M : ZMod n → ZMod n) (edge : ZMod n)
    (hright : sourceFiber M (edge + 1) = ∅) :
    filteredRecord (sourceFiber M) (singletonBoundaryRecord edge) = none := by
  unfold filteredRecord singletonBoundaryRecord
  rw [expandBlock_sourceFiber_singleton, expandBlock_sourceFiber_singleton, hright]
  simp

/-- Filtering a specified coarse record preserves its exact ordered parent
fields when the two source-block pullbacks are known. -/
theorem filteredRecord_coarseRecord
    (M : ZMod n → ZMod n) (leftSites rightSites : Finset (ZMod n))
    (left right : Finset (ZMod n))
    (hleft : expandBlock (sourceFiber M) leftSites = left)
    (hright : expandBlock (sourceFiber M) rightSites = right)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty) :
    filteredRecord (sourceFiber M)
        ⟨leftSites, rightSites, leftSites ∪ rightSites⟩ =
      some ⟨left, right, left ∪ right⟩ := by
  have hUnion : expandBlock (sourceFiber M) (leftSites ∪ rightSites) = left ∪ right := by
    rw [expandBlock_union, hleft, hright]
  have hrecord :
      expandRecord (sourceFiber M) ⟨leftSites, rightSites, leftSites ∪ rightSites⟩ =
        ⟨left, right, left ∪ right⟩ := by
    apply fusionRecord_ext
    · exact hleft
    · exact hright
    · exact hUnion
  unfold filteredRecord
  rw [hleft, hright, hrecord]
  simp [leftNonempty.ne_empty, rightNonempty.ne_empty]

/-- A list with only two retained entries filters to them in their original
order. The decomposition explicitly records the two occurrence positions. -/
theorem filterMap_two_selected_in_order
    {α β : Type*} [DecidableEq α]
    (f : α → Option β) (before middle after : List α)
    (a b : α) (first second : β)
    (hfirst : f a = some first) (hsecond : f b = some second)
    (hbefore : before.filterMap f = [])
    (hmiddle : middle.filterMap f = [])
    (hafter : after.filterMap f = []) :
    (before ++ [a] ++ middle ++ [b] ++ after).filterMap f = [first, second] := by
  simp [List.filterMap_append, hfirst, hsecond, hbefore, hmiddle, hafter]

/-- A two-record prefix and a retained suffix record exhaust a filtered list
of length three. Each phase is identified within the same original list. -/
theorem filterMap_phases_of_three_records
    {α β : Type*} (f : α → Option β) (records : List α) (k : ℕ)
    (first second third : β)
    (hprefix : [first, second] <+ (records.take k).filterMap f)
    (hsuffix : third ∈ (records.drop k).filterMap f)
    (htotal : (records.filterMap f).length = 3) :
    (records.take k).filterMap f = [first, second] ∧
      (records.drop k).filterMap f = [third] := by
  have hsplit : (records.take k).filterMap f ++ (records.drop k).filterMap f =
      records.filterMap f := by
    rw [← List.filterMap_append, List.take_append_drop]
  have hsuffixSub : [third] <+ (records.drop k).filterMap f :=
    List.singleton_sublist.mpr hsuffix
  have hprefixLength := hprefix.length_le
  have hsuffixLength := hsuffixSub.length_le
  have hsum : ((records.take k).filterMap f).length +
      ((records.drop k).filterMap f).length = 3 := by
    rw [← List.length_append, hsplit]
    exact htotal
  have hprefixLength' :
      ((records.take k).filterMap f).length = 2 := by
    simp only [List.length_cons, List.length_nil] at hprefixLength hsuffixLength
    omega
  have hsuffixLength' :
      ((records.drop k).filterMap f).length = 1 := by
    omega
  constructor
  · exact (hprefix.eq_of_length (by simp [hprefixLength'])).symm
  · exact (hsuffixSub.eq_of_length (by simp [hsuffixLength'])).symm

/-- Once the variable phase contributes two records and the selected sentinel
contributes one, a rank-four-to-rank-one length budget excludes any further
filtered record in the suffix. -/
theorem filterMap_three_records_of_length
    {α β : Type*} (f : α → Option β)
    (variableEvents suffix : List α) (sentinel : α)
    (first second third : β)
    (hvariables : variableEvents.filterMap f = [first, second])
    (hsentinel : f sentinel = some third)
    (htotal : ((variableEvents ++ sentinel :: suffix).filterMap f).length = 3) :
    (variableEvents ++ sentinel :: suffix).filterMap f = [first, second, third] := by
  have htotal' := htotal
  rw [List.filterMap_append, hvariables] at htotal'
  simp only [List.filterMap_cons, hsentinel, List.length_append,
    List.length_cons, List.length_nil] at htotal'
  have hsuffix : suffix.filterMap f = [] := by
    cases hfiltered : suffix.filterMap f with
    | nil => rfl
    | cons x xs =>
        simp only [hfiltered, List.length_cons] at htotal'
        omega
  rw [List.filterMap_append, hvariables]
  simp [hsentinel, hsuffix]

end ComposableWitnessGeometry.RankFourFiltering

#print axioms ComposableWitnessGeometry.RankFourFiltering.filteredRecord_singletonBoundary
#print axioms ComposableWitnessGeometry.RankFourFiltering.filteredRecord_coarseRecord
#print axioms ComposableWitnessGeometry.RankFourFiltering.filterMap_two_selected_in_order
#print axioms ComposableWitnessGeometry.RankFourFiltering.filterMap_phases_of_three_records
#print axioms ComposableWitnessGeometry.RankFourFiltering.filterMap_three_records_of_length
