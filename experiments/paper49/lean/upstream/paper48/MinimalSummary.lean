import LogMinimality

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

inductive MinimalSummary (n : ℕ) where
  | placed (summary : RawSummary n)
  | terminal (history : Log n)

noncomputable def minimize (s : RawSummary n) : MinimalSummary n := by
  classical
  exact if IsConstant s.position then .terminal s.history else .placed s

theorem isConstant_iff_rank_one (f : ZMod n → ZMod n) :
    IsConstant f ↔ (Finset.univ.image f).card = 1 := by
  constructor
  · intro hc
    have hi : Finset.univ.image f = {f 0} := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        exact hc a 0
      · rintro rfl
        exact ⟨0, rfl⟩
    simp [hi]
  · intro h a b
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
    have all (i : ZMod n) : f i = q := by
      have hi : f i ∈ Finset.univ.image f :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simpa [hq] using hi
    exact (all a).trans (all b).symm

noncomputable def MinimalSummary.mul : MinimalSummary n → MinimalSummary n → MinimalSummary n
  | .placed a, .placed b => minimize (a.mul b)
  | .placed a, .terminal k =>
      .terminal (a.history ++ k.filterMap (filteredRecord (sourceFiber a.position)))
  | .terminal l, _ => .terminal l

/-- The tagged product computes the actual minimized concatenation without
using either forgotten phase. -/
theorem minimize_summarize_append (F : Finset (ZMod n)) (u v : Word) (hn : 2 ≤ n) :
    minimize (summarize F (u ++ v)) =
      (minimize (summarize F u)).mul (minimize (summarize F v)) := by
  classical
  let a := summarize F u
  let b := summarize F v
  rw [summarize_append F u v hn]
  change minimize (a.mul b) = (minimize a).mul (minimize b)
  by_cases ha : IsConstant a.position
  · have hc : IsConstant (a.mul b).position := fun x y => congrArg b.position (ha x y)
    have hlog : (a.mul b).history = a.history := by
      have he := suffix_history_of_constant F u v hn ha
      rwa [summarize_append F u v hn] at he
    simp [minimize, ha, hc, MinimalSummary.mul, hlog]
  · by_cases hb : IsConstant b.position
    · have hc : IsConstant (b.position ∘ a.position) := fun x y => hb (a.position x) (a.position y)
      simp [minimize, ha, hb, hc, MinimalSummary.mul, RawSummary.mul]
    · simp only [show minimize a = .placed a from if_neg ha,
        show minimize b = .placed b from if_neg hb, MinimalSummary.mul]

omit [NeZero n] in
theorem minimize_eq_iff (a b : RawSummary n) :
    minimize a = minimize b ↔ LogCompatible a b := by
  classical
  by_cases ha : IsConstant a.position <;> by_cases hb : IsConstant b.position
  · simp [minimize, LogCompatible, ha, hb]
  · have hm : a.position ≠ b.position := fun h => hb (h ▸ ha)
    simp [minimize, LogCompatible, ha, hb, hm]
  · have hm : a.position ≠ b.position := fun h => ha (h.symm ▸ hb)
    simp [minimize, LogCompatible, ha, hb, hm]
  · simp [minimize, LogCompatible, ha, hb, RawSummary.ext_iff, and_comm]

def logContextSetoid (F : Finset (ZMod n)) : Setoid Word where
  r x y := ∀ u v : Word,
    (summarize F (u ++ (x ++ v))).history = (summarize F (u ++ (y ++ v))).history
  iseqv := ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm,
    fun h₁ h₂ u v => (h₁ u v).trans (h₂ u v)⟩

theorem contextSetoid_iff_minimize_eq (F : Finset (ZMod n)) (x y : Word) (hn : 3 ≤ n) :
    (logContextSetoid F).r x y ↔ minimize (summarize F x) = minimize (summarize F y) := by
  change (∀ u v : Word, (summarize F (u ++ (x ++ v))).history =
    (summarize F (u ++ (y ++ v))).history) ↔ _
  rw [minimize_eq_iff, ← all_rank_log_minimality F x y hn]
  simp only [TwoSidedSeparates, not_ne_iff]

abbrev ActualMinimalSummary (F : Finset (ZMod n)) :=
  {s : MinimalSummary n // ∃ w : Word, minimize (summarize F w) = s}

noncomputable def contextQuotientToActualMinimal (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    Quotient (logContextSetoid F) → ActualMinimalSummary F :=
  Quotient.lift (fun w => ⟨minimize (summarize F w), w, rfl⟩)
    (fun x y h => Subtype.ext ((contextSetoid_iff_minimize_eq F x y hn).mp h))

noncomputable def contextQuotientEquivActualMinimal (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    Quotient (logContextSetoid F) ≃ ActualMinimalSummary F :=
  Equiv.ofBijective (contextQuotientToActualMinimal F hn) (by
    constructor
    · intro a b
      induction a, b using Quotient.inductionOn₂ with
      | _ x y =>
          intro h
          exact Quotient.sound
            ((contextSetoid_iff_minimize_eq F x y hn).mpr (congrArg Subtype.val h))
    · rintro ⟨s, w, rfl⟩
      exact ⟨Quotient.mk _ w, rfl⟩)

/-- Every exact composable encoding must preserve the distinctions in the
actual minimal summary. The representation type is not prescribed. -/
theorem encoding_eq_implies_minimize_eq (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {A : Type*} (encode : Word → A) (mul : A → A → A) (read : A → Log n)
    (composes : ∀ u v : Word, encode (u ++ v) = mul (encode u) (encode v))
    (observes : ∀ w : Word, read (encode w) = (summarize F w).history)
    {x y : Word} (h : encode x = encode y) :
    minimize (summarize F x) = minimize (summarize F y) := by
  apply (contextSetoid_iff_minimize_eq F x y hn).mp
  intro u v
  rw [← observes, ← observes, composes u, composes u, composes x v, composes y v, h]

end HistoryContextAlgebra
