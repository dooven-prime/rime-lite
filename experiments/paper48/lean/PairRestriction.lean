import TwoPacketMaximum
import LogMinimality

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogReplay

variable {n : ℕ} [NeZero n]

/-- Keep a record only when its two ordered parents separate the
chosen atoms, and remember which atom was at port one. -/
def pairRecord (i j : ZMod n) (e : FusionRecord (ZMod n)) : Option Bool :=
  if i ∈ e.right ∧ j ∈ e.left then some true else
    if i ∈ e.left ∧ j ∈ e.right then some false else none

theorem effectiveEvent_pairRecord (s : Execution n (ZMod n)) (f : ZMod n → ZMod n)
    (hs : s.placed = placementOfMap f) (i j : ZMod n) (l : Letter) :
    (effectiveEvent s l).bind (pairRecord i j) = pairEvent (f i) (f j) l := by
  cases l with
  | p => rfl
  | d =>
      by_cases h₀ : (sourceFiber f 0).Nonempty <;> by_cases h₁ : (sourceFiber f 1).Nonempty
      · simp [effectiveEvent, hs, placementOfMap, h₀, h₁, pairRecord, pairEvent]
      · have missing (a : ZMod n) : f a ≠ 1 :=
          fun h => h₁ ⟨a, (mem_sourceFiber f a 1).mpr h⟩
        simp [effectiveEvent, hs, placementOfMap, h₀, h₁, pairEvent, missing]
      · have missing (a : ZMod n) : f a ≠ 0 :=
          fun h => h₀ ⟨a, (mem_sourceFiber f a 0).mpr h⟩
        simp [effectiveEvent, hs, placementOfMap, h₀, h₁, pairEvent, missing]
      · have missing (a : ZMod n) : f a ≠ 0 :=
          fun h => h₀ ⟨a, (mem_sourceFiber f a 0).mpr h⟩
        simp [effectiveEvent, hs, placementOfMap, h₀, h₁, pairEvent, missing]

omit [NeZero n] in
theorem forwardMapStep_apply_pointStep (f : ZMod n → ZMod n) (l : Letter) (i : ZMod n) :
    forwardMapStep f l i = pointStep l (f i) := by
  cases l <;> rfl

theorem pairLog_eq_filtered_actual (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (f : ZMod n → ZMod n) (hs : s.placed = placementOfMap f)
    (i j : ZMod n) (word : Word) (hn : 2 ≤ n) :
    (eventTrace F s word).filterMap (pairRecord i j) = pairLog (f i) (f j) word := by
  induction word generalizing s f with
  | nil => rfl
  | cons l w ih =>
      have ht := ih (step F s l) (forwardMapStep f l)
        (step_placementOfMap F s f l hn hs)
      rw [eventTrace, List.filterMap_append, ht]
      simp only [pairLog, forwardMapStep_apply_pointStep]
      congr 1
      rw [← effectiveEvent_pairRecord s f hs i j l]
      cases effectiveEvent s l with
      | none => rfl
      | some e => cases pairRecord i j e <;> rfl

def PairCovers (f : ZMod n → ZMod n) (i j : ZMod n) : Prop :=
  ∀ a, f a = f i ∨ f a = f j

theorem effectiveEvent_none_of_covered_pairEvent_none (s : Execution n (ZMod n))
    (f : ZMod n → ZMod n) (hs : s.placed = placementOfMap f) (i j : ZMod n)
    (covers : PairCovers f i j) (hn : 2 ≤ n) (l : Letter)
    (he : pairEvent (f i) (f j) l = none) : effectiveEvent s l = none := by
  cases l with
  | p => rfl
  | d =>
      by_cases h₀ : (sourceFiber f 0).Nonempty
      · by_cases h₁ : (sourceFiber f 1).Nonempty
        · obtain ⟨a, ha⟩ := h₀
          obtain ⟨b, hb⟩ := h₁
          have ha' := (mem_sourceFiber f a 0).mp ha
          have hb' := (mem_sourceFiber f b 1).mp hb
          have h₀₁ := zero_ne_one_of_ring_size (n := n) hn
          rcases covers a with hi | hj <;> rcases covers b with h'i | h'j
          · exact (h₀₁ ((hi.symm.trans ha').symm.trans (h'i.symm.trans hb'))).elim
          · simp [pairEvent, hi.symm.trans ha', h'j.symm.trans hb', h₀₁] at he
          · simp [pairEvent, hj.symm.trans ha', h'i.symm.trans hb'] at he
          · exact (h₀₁ ((hj.symm.trans ha').symm.trans (h'j.symm.trans hb'))).elim
        · simp [effectiveEvent, hs, placementOfMap, h₀, h₁]
      · simp [effectiveEvent, hs, placementOfMap, h₀]

/-- With only the two named packets present, silence of the restriction
is also silence of the whole actual trace. -/
theorem actualTrace_nil_of_covered_pairLog_nil (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (f : ZMod n → ZMod n) (hs : s.placed = placementOfMap f)
    (i j : ZMod n) (covers : PairCovers f i j) (word : Word) (hn : 2 ≤ n)
    (he : pairLog (f i) (f j) word = []) : eventTrace F s word = [] := by
  induction word generalizing s f with
  | nil => rfl
  | cons l w ih =>
      obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.mp
        (show (pairEvent (f i) (f j) l).toList ++
          pairLog (pointStep l (f i)) (pointStep l (f j)) w = [] from he)
      have h₁' : pairEvent (f i) (f j) l = none := by
        cases h : pairEvent (f i) (f j) l <;> simp_all
      let g := forwardMapStep f l
      have hcover : PairCovers g i j := by
        intro a
        simp only [g, forwardMapStep_apply_pointStep]
        exact (covers a).imp (congrArg (pointStep l)) (congrArg (pointStep l))
      have ht : eventTrace F (step F s l) w = [] := ih _ g
        (step_placementOfMap F s f l hn hs) hcover
        (by simpa only [g, forwardMapStep_apply_pointStep] using h₂)
      simp [eventTrace, ht, effectiveEvent_none_of_covered_pairEvent_none s f hs i j covers hn l h₁']

theorem rightSeparates_of_pairLog (F : Finset (ZMod n)) (x y v : Word) (i j : ZMod n)
    (hn : 2 ≤ n) (hold : (summarize F x).history = (summarize F y).history)
    (hpair : pairLog ((summarize F x).position i) ((summarize F x).position j) v ≠
      pairLog ((summarize F y).position i) ((summarize F y).position j) v) :
    RightSeparates F x y v := by
  intro eq
  change eventTrace F (singletonExecution n) (x ++ v) =
    eventTrace F (singletonExecution n) (y ++ v) at eq
  rw [eventTrace_append, eventTrace_append] at eq
  change eventTrace F (singletonExecution n) x = eventTrace F (singletonExecution n) y at hold
  rw [hold] at eq
  have h := congrArg (List.filterMap (pairRecord i j)) (List.append_cancel_left eq)
  rw [pairLog_eq_filtered_actual F _ _ (summarize_placed F x hn) i j v hn,
      pairLog_eq_filtered_actual F _ _ (summarize_placed F y hn) i j v hn] at h
  exact hpair h

theorem sharp_log_separating_suffix (F : Finset (ZMod n)) (x y : Word) (hn : 3 ≤ n)
    (h : ¬ LogCompatible (summarize F x) (summarize F y)) :
    ∃ v : Word, v.length ≤ sharpDepth n ∧ RightSeparates F x y v := by
  by_cases hl : (summarize F x).history = (summarize F y).history
  · have hmap : (summarize F x).position ≠ (summarize F y).position :=
      fun he => h ⟨hl, Or.inl he⟩
    have core (u v : Word)
        (same : (summarize F u).history = (summarize F v).history)
        (hm : (summarize F u).position ≠ (summarize F v).position)
        (hconst : ¬ IsConstant (summarize F u).position) :
        ∃ w : Word, w.length ≤ sharpDepth n ∧ RightSeparates F u v w := by
      let f := (summarize F u).position
      let g := (summarize F v).position
      have hi : ∃ i, f i ≠ g i := by
        by_contra! he
        exact hm (funext he)
      obtain ⟨i, hi⟩ := hi
      have hj : ∃ j, f i ≠ f j := by
        by_contra! he
        exact hconst (fun a b => (he a).symm.trans (he b))
      obtain ⟨j, hj⟩ := hj
      have maxCost := firstFusionCost_le_sharpDepth (f i) (f j) hj
      by_cases hgj : g i = g j
      · obtain ⟨w, hw, hlog⟩ := (firstFusionCost_exact (f i) (f j) hj (by omega)).1
        refine ⟨w, hw ▸ maxCost, rightSeparates_of_pairLog F u v w i j (by omega) same ?_⟩
        change pairLog (f i) (f j) w ≠ pairLog (g i) (g j) w
        rwa [hgj, pairLog_eq_nil_of_same _ _ (by omega : 2 ≤ n)]
      · have hd : (f i, f j) ≠ (g i, g j) := fun he => hi (congrArg Prod.fst he)
        obtain ⟨w, hw, hs⟩ := (two_packet_exact_separation _ _ _ _ hj hgj hd (by omega)).1
        refine ⟨w, ?_, rightSeparates_of_pairLog F u v w i j (by omega) same hs⟩
        rw [hw]
        exact (Nat.min_le_left _ _).trans maxCost
    by_cases hx : IsConstant (summarize F x).position
    · have hy : ¬ IsConstant (summarize F y).position := fun hy => h ⟨hl, Or.inr ⟨hx, hy⟩⟩
      obtain ⟨v, hv, hs⟩ := core y x hl.symm hmap.symm hy
      exact ⟨v, hv, hs.symm⟩
    · exact core x y hl hmap hx
  · exact ⟨[], Nat.zero_le _, by simpa [RightSeparates] using hl⟩

end HistoryContextAlgebra
