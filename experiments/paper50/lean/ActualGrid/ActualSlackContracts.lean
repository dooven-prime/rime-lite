import ActualGrid.ActualRelaxedRankBound

/-! Uniform control of full translations, in contrast to raw generator control. -/

namespace ComposableWitnessGeometry.ActualSlackContracts

open HistoryContextAlgebra ActualFactorialContexts ActualRelaxedDimension ActualRelaxedExistence
open ActualRelaxedRankBound RelaxedJointDimension

noncomputable section

inductive Contract
  | right | separate | joint
  deriving DecidableEq

def Code {X : Type*} (kind : Contract) (mul : X → X → X) (s epsilon : ℝ) (d : ℕ) : Prop :=
  ∃ E : X → EuclideanSpace ℝ (Fin d),
    Function.Injective E ∧
    (∀ x, ‖E x‖ ≤ 1) ∧
    (∀ ⦃x y⦄, x ≠ y → s ^ 2 ≤ dist (E x) (E y) ^ 2) ∧
    match kind with
    | .right => ∀ x x' y, dist (E (mul x y)) (E (mul x' y)) ^ 2 ≤
        (1 + epsilon) ^ 2 * dist (E x) (E x') ^ 2
    | .separate =>
        (∀ x x' y, dist (E (mul x y)) (E (mul x' y)) ^ 2 ≤
          (1 + epsilon) ^ 2 * dist (E x) (E x') ^ 2) ∧
        (∀ x y y', dist (E (mul x y)) (E (mul x y')) ^ 2 ≤
          (1 + epsilon) ^ 2 * dist (E y) (E y') ^ 2)
    | .joint => ∀ x x' y y', dist (E (mul x y)) (E (mul x' y')) ^ 2 ≤
        (1 + epsilon) ^ 2 * (dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2)

private theorem code_separate_of_joint {X : Type*} {mul : X → X → X} {s e : ℝ} {d : ℕ}
    (h : Code .joint mul s e d) : Code .separate mul s e d := by
  obtain ⟨E, hi, hb, hg, hc⟩ := h
  exact ⟨E, hi, hb, hg, fun x x' y => by simpa using hc x x' y y,
    fun x y y' => by simpa using hc x x y y'⟩

private theorem code_right_of_separate {X : Type*} {mul : X → X → X} {s e : ℝ} {d : ℕ}
    (h : Code .separate mul s e d) : Code .right mul s e d := by
  obtain ⟨E, hi, hb, hg, hc, _⟩ := h
  exact ⟨E, hi, hb, hg, hc⟩

private theorem code_of_joint {X : Type*} {mul : X → X → X} {s e : ℝ} {d : ℕ}
    (kind : Contract) (h : Code .joint mul s e d) : Code kind mul s e d := by
  cases kind
  exacts [code_right_of_separate (code_separate_of_joint h), code_separate_of_joint h, h]

private theorem code_to_right {X : Type*} {mul : X → X → X} {s e : ℝ} {d : ℕ}
    (kind : Contract) (h : Code kind mul s e d) : Code .right mul s e d := by
  cases kind
  exacts [h, code_right_of_separate h, code_right_of_separate (code_separate_of_joint h)]

variable {n : ℕ} [NeZero n]

def dimension (kind : Contract) (F : Finset (ZMod n)) (hn : 3 ≤ n) (s epsilon : ℝ) : ℕ :=
  sInf {d | Code kind (actualMul F hn) s epsilon d}

@[simp] theorem dimension_joint (F : Finset (ZMod n)) (hn : 3 ≤ n) (s e : ℝ) :
    dimension .joint F hn s e = actualRelaxedJointDimension F hn s e := rfl

theorem dimension_attained (kind : Contract) (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s e : ℝ) (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e) :
    Code kind (actualMul F hn) s e (dimension kind F hn s e) := by
  obtain ⟨d, hd⟩ := actualRelaxedJointCode_nonempty F hn s e hsq he
  unfold dimension
  exact Nat.sInf_mem (s := {d | Code kind (actualMul F hn) s e d}) ⟨d, code_of_joint kind hd⟩

theorem dimension_le_joint (kind : Contract) (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s e : ℝ) (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e) :
    dimension kind F hn s e ≤ actualRelaxedJointDimension F hn s e :=
  Nat.sInf_le (code_of_joint kind (actualRelaxedJointDimension_attained F hn s e hsq he))

theorem dimension_order (F : Finset (ZMod n)) (hn : 3 ≤ n) (s e : ℝ)
    (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e) :
    dimension .right F hn s e ≤ dimension .separate F hn s e ∧
      dimension .separate F hn s e ≤ dimension .joint F hn s e :=
  ⟨Nat.sInf_le (code_right_of_separate (dimension_attained .separate F hn s e hsq he)),
    dimension_le_joint .separate F hn s e hsq he⟩

theorem dimension_packing (kind : Contract) (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s e : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e) :
    ⌈Real.log (actualSummaryCard F) / Real.log (1 + 2 / s)⌉₊ ≤ dimension kind F hn s e := by
  obtain ⟨E, _, hb, hg, _⟩ := dimension_attained kind F hn s e hsq he
  exact actual_embedding_packing_lower_bound F hn s hs E hb hg

theorem dimension_grid (kind : Contract) (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {r : ℕ} (hr : 2 ≤ r) (room : 4 * r ≤ n)
    (s e : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e)
    (hbudget : e ≤ (3 * s ^ 2 / 8) / (32 * (12 : ℝ) ^ r)) :
    2 ^ (⌈(3 * s ^ 2 / 8) * r / 2⌉₊ + 1) - 1 ≤ dimension kind F hn s e := by
  obtain ⟨E, _, hb, hg, hc⟩ := code_to_right kind (dimension_attained kind F hn s e hsq he)
  exact actual_relaxed_right_embedding_rank_lower_bound F hn hr room s e hs he hbudget E hb hg hc

end

end ComposableWitnessGeometry.ActualSlackContracts
