import TwoPacketGeometry

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

/-- True means the first named packet moves into the second. -/
def pairEvent (a b : ZMod n) : Letter → Option Bool
  | .p => none
  | .d => if a = 1 ∧ b = 0 then some true else
      if a = 0 ∧ b = 1 then some false else none

def pairLog (a b : ZMod n) : Word → List Bool
  | [] => []
  | l :: w => (pairEvent a b l).toList ++ pairLog (pointStep l a) (pointStep l b) w

omit [NeZero n] in
theorem pairLog_append (a b : ZMod n) (u v : Word) :
    pairLog a b (u ++ v) = pairLog a b u ++ pairLog (wordMap u a) (wordMap u b) v := by
  induction u generalizing a b with
  | nil => rfl
  | cons l u ih =>
      simp only [List.cons_append, pairLog, ih, wordMap_cons, List.append_assoc]

omit [NeZero n] in
theorem pairEvent_true_iff (a b : ZMod n) (l : Letter) :
    pairEvent a b l = some true ↔ l = .d ∧ a = 1 ∧ b = 0 := by
  cases l with
  | p => simp [pairEvent]
  | d =>
      by_cases h : a = 1 ∧ b = 0
      · simp [pairEvent, h]
      · by_cases h' : a = 0 ∧ b = 1 <;> simp [pairEvent, h, h']

omit [NeZero n] in
theorem pairEvent_of_next_ne (a b : ZMod n) (l : Letter)
    (h : pointStep l a ≠ pointStep l b) : pairEvent a b l = none := by
  cases l with
  | p => rfl
  | d =>
      have hleft : ¬ (a = 1 ∧ b = 0) := by
        rintro ⟨rfl, rfl⟩
        exact h (by
          change collapsePosition 1 = collapsePosition 0
          simp [collapsePosition])
      have hright : ¬ (a = 0 ∧ b = 1) := by
        rintro ⟨rfl, rfl⟩
        exact h (by
          change collapsePosition 0 = collapsePosition 1
          simp [collapsePosition])
      simp [pairEvent, hleft, hright]

omit [NeZero n] in
theorem pairLog_nil_of_distinct_endpoint (a b : ZMod n) (w : Word)
    (hne : wordMap w a ≠ wordMap w b) : pairLog a b w = [] := by
  induction w generalizing a b with
  | nil => rfl
  | cons l w ih =>
      simp only [wordMap_cons] at hne
      have hp : pointStep l a ≠ pointStep l b := fun h => hne (congrArg (wordMap w) h)
      simp [pairLog, pairEvent_of_next_ne _ _ _ hp, ih _ _ hne]

omit [NeZero n] in
theorem pairEvent_swap (a b : ZMod n) (l : Letter) (hn : 2 ≤ n) :
    pairEvent b a l = (pairEvent a b l).map Bool.not := by
  cases l with
  | p => rfl
  | d =>
      have h01 := zero_ne_one_of_ring_size (n := n) hn
      by_cases h : a = 1 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        simp [pairEvent, h01]
      · by_cases h' : a = 0 ∧ b = 1
        · obtain ⟨rfl, rfl⟩ := h'
          simp [pairEvent, h01]
        · have h₁ : ¬ (b = 1 ∧ a = 0) := fun k => h' k.symm
          have h₂ : ¬ (b = 0 ∧ a = 1) := fun k => h k.symm
          simp [pairEvent, h, h', h₁, h₂]

omit [NeZero n] in
theorem pairLog_swap (a b : ZMod n) (w : Word) (hn : 2 ≤ n) :
    pairLog b a w = (pairLog a b w).map Bool.not := by
  induction w generalizing a b with
  | nil => rfl
  | cons l w ih =>
      simp only [pairLog, pairEvent_swap a b l hn, List.map_append]
      rw [ih]
      cases pairEvent a b l <;> rfl

omit [NeZero n] in
theorem pairLog_eq_nil_of_same (a : ZMod n) (w : Word) (hn : 2 ≤ n) :
    pairLog a a w = [] := by
  induction w generalizing a with
  | nil => rfl
  | cons l w ih =>
      have he : pairEvent a a l = none := by
        cases l with
        | p => rfl
        | d =>
            have h := zero_ne_one_of_ring_size (n := n) hn
            by_cases ha : a = 0 <;> simp [pairEvent, ha, h]
      simp [pairLog, he, ih]

theorem directedCost_le_of_true (a b : ZMod n) (w : Word) (hn : 2 ≤ n)
    (ht : true ∈ pairLog a b w) : directedCost a b ≤ w.length := by
  induction w generalizing a b with
  | nil => simp [pairLog] at ht
  | cons l w ih =>
      rw [pairLog, List.mem_append] at ht
      rcases ht with ht | ht
      · have he : pairEvent a b l = some true := by
          cases h : pairEvent a b l with
          | none => simp [h] at ht
          | some v =>
              simp [h] at ht
              subst v
              rfl
        obtain ⟨_, rfl, rfl⟩ := (pairEvent_true_iff a b l).mp he
        rw [directedCost_at_ports hn]
        simp
      · have hne : pointStep l a ≠ pointStep l b := by
          intro he
          simp [he, pairLog_eq_nil_of_same _ _ hn] at ht
        have hc := directedCost_le_step hn l a b hne
        have hp := ih _ _ ht
        simp only [List.length_cons]
        omega

theorem firstFusionCost_le_of_pairLog_ne_nil (a b : ZMod n) (w : Word) (hn : 2 ≤ n)
    (h : pairLog a b w ≠ []) : firstFusionCost a b ≤ w.length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  cases x with
  | true => exact (Nat.min_le_left _ _).trans (directedCost_le_of_true a b w hn hx)
  | false =>
      have hh : true ∈ pairLog b a w := by
        rw [pairLog_swap a b w hn]
        exact List.mem_map.mpr ⟨false, hx, rfl⟩
      exact (Nat.min_le_right _ _).trans (directedCost_le_of_true b a w hn hh)

theorem pairLog_directedWord (a b : ZMod n) (hne : a ≠ b) (hn : 2 ≤ n) :
    pairLog a b (directedWord a b) = [true] := by
  obtain ⟨ha, hb⟩ := directedStem_at_ports a b hne
  have hpre : pairLog a b (directedStem a b) = [] :=
    pairLog_nil_of_distinct_endpoint _ _ _ (fun h =>
      (zero_ne_one_of_ring_size (n := n) hn) (hb.symm.trans (h.symm.trans ha)))
  simp [directedWord, pairLog_append, hpre, ha, hb, pairLog, pairEvent]

/-- The least first-fusion cost is realized, and every shorter word is silent. -/
theorem firstFusionCost_exact (a b : ZMod n) (hne : a ≠ b) (hn : 2 ≤ n) :
    (∃ w : Word, w.length = firstFusionCost a b ∧ pairLog a b w ≠ []) ∧
    (∀ w : Word, w.length < firstFusionCost a b → pairLog a b w = []) := by
  constructor
  · by_cases h : directedCost a b ≤ directedCost b a
    · refine ⟨directedWord a b, ?_, ?_⟩
      · rw [directedWord_length _ _ hne, firstFusionCost, min_eq_left h]
      · simp [pairLog_directedWord a b hne hn]
    · refine ⟨directedWord b a, ?_, ?_⟩
      · rw [directedWord_length _ _ hne.symm, firstFusionCost, min_eq_right (by omega)]
      · rw [pairLog_swap b a _ hn, pairLog_directedWord b a hne.symm hn]
        simp
  · intro w hw
    by_contra h
    have := firstFusionCost_le_of_pairLog_ne_nil a b w hn h
    omega

end HistoryContextAlgebra
