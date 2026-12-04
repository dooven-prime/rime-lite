import FusionLogInterpretation.PacketInterpretation

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogCompression FusionLogReplay FusionLogInterpretation

variable {n : ℕ} [NeZero n]
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- Unlike the occupied-slot preserving M4-C interpretation, an empty
interpreted block is a hole. -/
def normalizePacket (A : Finset α) : Option (Finset α) :=
  if A = ∅ then none else some A

def filteredPlacement (labels : ι → Finset α) (P : Placement n (Finset ι)) :
    Placement n (Finset α) :=
  fun q => (P q).bind (fun A => normalizePacket (expandBlock labels A))

def filteredRecord (labels : ι → Finset α) (event : FusionRecord ι) :
    Option (FusionRecord α) :=
  if expandBlock labels event.left = ∅ ∨ expandBlock labels event.right = ∅
    then none else some (expandRecord labels event)

private theorem normalizePacket_union (A B : Finset α) :
    normalizePacket (A ∪ B) =
      match normalizePacket A, normalizePacket B with
      | none, other => other
      | other, none => other
      | some U, some V => some (U ∪ V) := by
  by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;>
    simp [normalizePacket, Finset.union_eq_empty, hA, hB]

omit [NeZero n] in
theorem filteredPlacement_fusion (labels : ι → Finset α) (P : Placement n (Finset ι)) :
    filteredPlacement labels (fusionPlacement P) = fusionPlacement (filteredPlacement labels P) := by
  funext q
  by_cases h0 : q = 0
  · subst q
    cases hp0 : P 0 with
    | none => cases hp1 : P 1 <;> simp [filteredPlacement, fusionPlacement, hp0, hp1]
    | some A =>
        cases hp1 : P 1 with
        | none =>
            cases hA : normalizePacket (expandBlock labels A) <;>
              simp [filteredPlacement, fusionPlacement, hp0, hp1, hA]
        | some B =>
            cases hA : normalizePacket (expandBlock labels A) <;>
              cases hB : normalizePacket (expandBlock labels B) <;>
              simp [filteredPlacement, fusionPlacement, hp0, hp1, expandBlock_union,
                normalizePacket_union, hA, hB]
  · simp only [filteredPlacement, fusionPlacement, if_neg h0]
    by_cases h1 : q = 1 <;> simp [h1]

theorem step_placement_filtered (labels : ι → Finset α)
    (G : Finset ι) (F : Finset α) (source : Execution n ι) (actual : Execution n α)
    (same : actual.placed = filteredPlacement labels source.placed) (a : Letter) :
    (step F actual a).placed = filteredPlacement labels (step G source a).placed := by
  cases a with
  | p =>
      change rotate 1 actual.placed = filteredPlacement labels (rotate 1 source.placed)
      rw [same]
      rfl
  | d =>
      change (stepDefect F actual).placed = filteredPlacement labels (stepDefect G source).placed
      rw [stepDefect_placed_eq, stepDefect_placed_eq, same, filteredPlacement_fusion]

theorem run_placement_filtered (labels : ι → Finset α)
    (G : Finset ι) (F : Finset α) (source : Execution n ι) (actual : Execution n α)
    (same : actual.placed = filteredPlacement labels source.placed) (word : List Letter) :
    (run F actual word).placed = filteredPlacement labels (run G source word).placed := by
  induction word generalizing source actual with
  | nil => exact same
  | cons a rest ih =>
      exact ih (step G source a) (step F actual a)
        (step_placement_filtered labels G F source actual same a)

omit [NeZero n] in
theorem effectiveEvent_filtered (labels : ι → Finset α)
    (source : Execution n ι) (actual : Execution n α)
    (same : actual.placed = filteredPlacement labels source.placed) (a : Letter) :
    effectiveEvent actual a = (effectiveEvent source a).bind (filteredRecord labels) := by
  cases a with
  | p => rfl
  | d =>
      cases hp0 : source.placed 0 with
      | none => simp [effectiveEvent, same, filteredPlacement, hp0]
      | some A =>
          cases hp1 : source.placed 1 with
          | none =>
              by_cases hA : expandBlock labels A = ∅ <;>
                simp [effectiveEvent, same, filteredPlacement, normalizePacket, hp0, hp1, hA]
          | some B =>
              by_cases hA : expandBlock labels A = ∅ <;>
                by_cases hB : expandBlock labels B = ∅ <;>
                simp [effectiveEvent, same, filteredPlacement, filteredRecord, normalizePacket,
                  expandRecord, expandBlock_union, hp0, hp1, hA, hB]

theorem eventTrace_filtered (labels : ι → Finset α)
    (G : Finset ι) (F : Finset α) (source : Execution n ι) (actual : Execution n α)
    (same : actual.placed = filteredPlacement labels source.placed) (word : List Letter) :
    eventTrace F actual word = (eventTrace G source word).filterMap (filteredRecord labels) := by
  induction word generalizing source actual with
  | nil => rfl
  | cons a rest ih =>
      have tail := ih (step G source a) (step F actual a)
        (step_placement_filtered labels G F source actual same a)
      simp only [eventTrace, List.filterMap_append]
      rw [tail, effectiveEvent_filtered labels source actual same a]
      cases effectiveEvent source a with
      | none => rfl
      | some e => cases filteredRecord labels e <;> rfl

theorem mem_expandBlock_sourceFiber (M : ZMod n → ZMod n)
    (A : Finset (ZMod n)) (a : ZMod n) :
    a ∈ expandBlock (sourceFiber M) A ↔ M a ∈ A := by
  rw [expandBlock, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, ha⟩
    rwa [(mem_sourceFiber M a q).mp ha]
  · intro ha
    exact ⟨M a, ha, (mem_sourceFiber M a (M a)).mpr rfl⟩

theorem filteredPlacement_singleton (M : ZMod n → ZMod n) :
    filteredPlacement (sourceFiber M) (singletonExecution n).placed = placementOfMap M := by
  funext q
  simp [singletonExecution, filteredPlacement, expandBlock, normalizePacket,
    placementOfMap, Finset.nonempty_iff_ne_empty]

/-- The suffix's independent singleton-seed log is sufficient to compute
the added actual log in the prefix placement represented by `M`. -/
theorem contextual_eventTrace_eq_filterMap (M : ZMod n → ZMod n)
    (G F : Finset (ZMod n)) (actual : Execution n (ZMod n))
    (same : actual.placed = placementOfMap M) (word : List Letter) :
    eventTrace F actual word =
      (eventTrace G (singletonExecution n) word).filterMap (filteredRecord (sourceFiber M)) :=
  eventTrace_filtered _ G F _ actual (same.trans (filteredPlacement_singleton M).symm) word

/-- Appending a suffix preserves the old full log and adds exactly the
filtered independent suffix log. -/
theorem contextual_fullLog_eq_append_filterMap (M : ZMod n → ZMod n)
    (G F : Finset (ZMod n)) (actual : LoggedExecution n (ZMod n))
    (same : actual.state.placed = placementOfMap M) (word : List Letter) :
    (runLogged F actual word).fullLog = actual.fullLog ++
      (eventTrace G (singletonExecution n) word).filterMap (filteredRecord (sourceFiber M)) := by
  rw [runLogged_fullLog, contextual_eventTrace_eq_filterMap M G F actual.state same]

end HistoryContextAlgebra

#print axioms HistoryContextAlgebra.run_placement_filtered
#print axioms HistoryContextAlgebra.effectiveEvent_filtered
#print axioms HistoryContextAlgebra.contextual_fullLog_eq_append_filterMap
