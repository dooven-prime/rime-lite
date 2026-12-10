import FilteredPacketInterpretation
import RegisteredAbsorptionChains.NoSplitting

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogCompression FusionLogReplay FusionLogInterpretation

variable {n : ℕ} [NeZero n]

abbrev Word := List Letter
abbrev Log (n : ℕ) := List (FusionRecord (ZMod n))

@[ext] structure RawSummary (n : ℕ) where
  position : ZMod n → ZMod n
  history : Log n

def wordMap (word : Word) : ZMod n → ZMod n :=
  forwardMapRun id word

omit [NeZero n] in
theorem forwardMapRun_comp (f g : ZMod n → ZMod n) (word : Word) :
    forwardMapRun (f ∘ g) word = forwardMapRun f word ∘ g := by
  induction word generalizing f with
  | nil => rfl
  | cons a rest ih =>
      change forwardMapRun (forwardMapStep (f ∘ g) a) rest =
        forwardMapRun (forwardMapStep f a) rest ∘ g
      cases a with
      | p => exact ih (forwardMapStep f .p)
      | d => exact ih (forwardMapStep f .d)

omit [NeZero n] in
theorem forwardMapRun_eq_wordMap (f : ZMod n → ZMod n) (word : Word) :
    forwardMapRun f word = wordMap word ∘ f :=
  forwardMapRun_comp id f word

omit [NeZero n] in
theorem wordMap_append (u v : Word) :
    (wordMap (n := n) (u ++ v)) = wordMap v ∘ wordMap u := by
  change (u ++ v).foldl forwardMapStep id = _
  rw [List.foldl_append]
  exact forwardMapRun_eq_wordMap _ v

theorem singleton_placement :
    (singletonExecution n).placed = placementOfMap id := by
  funext q
  have hfiber : sourceFiber (id : ZMod n → ZMod n) q = {q} := by
    ext a
    simp
  simp [singletonExecution, placementOfMap, hfiber]

def summarize (F : Finset (ZMod n)) (word : Word) : RawSummary n :=
  ⟨wordMap word, eventTrace F (singletonExecution n) word⟩

def RawSummary.mul (a b : RawSummary n) : RawSummary n :=
  ⟨b.position ∘ a.position, a.history ++ b.history.filterMap
    (filteredRecord (sourceFiber a.position))⟩

theorem summarize_placed (F : Finset (ZMod n)) (word : Word) (hn : 2 ≤ n) :
    (run F (singletonExecution n) word).placed = placementOfMap (summarize F word).position :=
  run_placementOfMap _ _ id _ hn singleton_placement

theorem summarize_fullLog (F : Finset (ZMod n)) (word : Word) :
    (summarize F word).history =
      (runLogged F ⟨singletonExecution n, []⟩ word).fullLog := by
  simp [summarize, runLogged_fullLog]

/-- The summary-only product is the actual chronological product. -/
theorem summarize_append (F : Finset (ZMod n)) (u v : Word) (hn : 2 ≤ n) :
    summarize F (u ++ v) = (summarize F u).mul (summarize F v) := by
  apply RawSummary.ext
  · exact wordMap_append u v
  · change eventTrace F (singletonExecution n) (u ++ v) = _
    rw [eventTrace_append, contextual_eventTrace_eq_filterMap
      (summarize F u).position F F _ (summarize_placed F u hn)]
    rfl

/-- Adding a fixed prefix acts on the complete log by a function of that log. -/
theorem prefix_history (F : Finset (ZMod n)) (u w : Word) (hn : 2 ≤ n) :
    (summarize F (u ++ w)).history =
      (summarize F u).history ++ (summarize F w).history.filterMap
        (filteredRecord (sourceFiber (summarize F u).position)) := by
  rw [summarize_append F u w hn]
  rfl

def RightSeparates (F : Finset (ZMod n)) (x y v : Word) : Prop :=
  (summarize F (x ++ v)).history ≠ (summarize F (y ++ v)).history

def TwoSidedSeparates (F : Finset (ZMod n)) (x y u v : Word) : Prop :=
  (summarize F (u ++ (x ++ v))).history ≠ (summarize F (u ++ (y ++ v))).history

theorem rightSeparates_of_twoSidedSeparates (F : Finset (ZMod n))
    {x y u v : Word} (hn : 2 ≤ n) (h : TwoSidedSeparates F x y u v) :
    RightSeparates F x y v := by
  intro eq
  apply h
  rw [prefix_history F u _ hn, prefix_history F u _ hn, eq]

theorem budget_prefix_elimination (F : Finset (ZMod n)) (x y : Word) (b : ℕ)
    (hn : 2 ≤ n) :
    (∃ u v : Word, u.length + v.length ≤ b ∧ TwoSidedSeparates F x y u v) ↔
      (∃ v : Word, v.length ≤ b ∧ RightSeparates F x y v) := by
  constructor
  · rintro ⟨u, v, hb, hs⟩
    exact ⟨v, by omega, rightSeparates_of_twoSidedSeparates F hn hs⟩
  · rintro ⟨v, hb, hs⟩
    exact ⟨[], v, by simpa using hb, hs⟩

end HistoryContextAlgebra
