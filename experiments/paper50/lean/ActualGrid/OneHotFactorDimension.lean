import ActualGrid.LeftGeneratorFactor

/-!
# Dimension lower bound for independent weighted one-hot factors

If every positive-weight factor can execute the two raw left generators, an
injective weighted one-hot code must contain a factor separating the fixed
terminal pair. The terminal-image theorem then gives the factorial coordinate
lower bound.
-/

namespace ComposableWitnessGeometry.OneHotFactorDimension

open HistoryContextAlgebra RegisteredAbsorptionChains ActualFactorialContexts
  LeftGeneratorFactor

variable {n : ℕ} [NeZero n]

/-- Coordinates of the weighted one-hot block code indexed by the disjoint
union of all factor state sets. -/
noncomputable def weightedOneHotCode {X J : Type*} (Q : J → Type*)
    (weight : J → ℝ) (factor : ∀ j, X → Q j) (x : X) :
    (Σ j, Q j) → ℝ := by
  classical
  exact fun coordinate =>
    if factor coordinate.1 x = coordinate.2 then Real.sqrt (weight coordinate.1) else 0

/-- A separating weighted one-hot code has a positive-weight block that
already separates the chosen pair. -/
theorem exists_positive_separating_factor {X J : Type*} (Q : J → Type*)
    (weight : J → ℝ) (hweight : ∀ j, 0 ≤ weight j) (factor : ∀ j, X → Q j)
    (injective : Function.Injective (weightedOneHotCode Q weight factor))
    {x y : X} (hne : x ≠ y) :
    ∃ j, 0 < weight j ∧ factor j x ≠ factor j y := by
  classical
  by_contra! hnone
  apply hne
  apply injective
  funext coordinate
  by_cases hpositive : 0 < weight coordinate.1
  · simp only [weightedOneHotCode, hnone coordinate.1 hpositive]
  · have hzero : weight coordinate.1 = 0 :=
      le_antisymm (le_of_not_gt hpositive) (hweight coordinate.1)
    simp [weightedOneHotCode, hzero]

/-- The real coordinate dimension of an injective independent left-factor
code is at least `(n / 2)!`. Zero-weight blocks need no update contract. -/
theorem weightedOneHot_factorial_dimension_bound
    (F : Finset (ZMod n)) (hn : 4 ≤ n)
    {J : Type*} [Fintype J] (Q : J → Type*) [∀ j, Fintype (Q j)]
    (weight : J → ℝ) (hweight : ∀ j, 0 ≤ weight j)
    (factor : ∀ j, ActualMinimalSummary F → Q j)
    (updateP updateD : ∀ j, Q j → Q j)
    (compatibleP : ∀ j, 0 < weight j → ∀ x,
      factor j (actualMul F (by omega) (wordSummary F [.p]) x) = updateP j (factor j x))
    (compatibleD : ∀ j, 0 < weight j → ∀ x,
      factor j (actualMul F (by omega) (wordSummary F [.d]) x) = updateD j (factor j x))
    (injective : Function.Injective
      (weightedOneHotCode Q weight factor)) :
    (n / 2).factorial ≤ Module.finrank ℝ ((Σ j, Q j) → ℝ) := by
  classical
  obtain ⟨plus, minus, _, hne, hbound⟩ :=
    actual_factorial_left_generator_terminal_image_bound F hn
  obtain ⟨j, hpositive, hseparates⟩ :=
    exists_positive_separating_factor Q weight hweight factor injective hne
  calc
    (n / 2).factorial ≤ Nat.card (factor j '' terminalSummaries F) :=
      hbound (factor j) (updateP j) (updateD j)
        (compatibleP j hpositive) (compatibleD j hpositive) hseparates
    _ ≤ Nat.card (Q j) := Nat.card_le_card_of_injective
      (fun state : factor j '' terminalSummaries F => state.val) Subtype.val_injective
    _ = Fintype.card (Q j) := Nat.card_eq_fintype_card
    _ ≤ ∑ i, Fintype.card (Q i) :=
      Finset.single_le_sum (f := fun i => Fintype.card (Q i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = Fintype.card (Σ i, Q i) := by simp only [Fintype.card_sigma]
    _ = Module.finrank ℝ ((Σ i, Q i) → ℝ) := by simp

/-- The identity factor has an injective one-hot realization with one
coordinate for every source state. -/
theorem identity_oneHotCode_injective (X : Type*) :
    Function.Injective (weightedOneHotCode (fun _ : Unit => X) (fun _ => 1)
      (fun _ x => x)) := by
  classical
  intro x y hcode
  by_contra hne
  have hcoordinate := congrFun hcode ⟨(), x⟩
  have hyx : y = x := by simpa [weightedOneHotCode] using hcoordinate
  exact hne hyx.symm

/-- Full-state one-hot coordinates preserve every distinction and support the
original deterministic updates as their factor updates. -/
theorem identity_oneHotCode_contract (X : Type*) [Fintype X]
    (update : Letter → X → X) :
    let factor : Unit → X → X := fun _ x => x
    Function.Injective (weightedOneHotCode (fun _ : Unit => X) (fun _ => 1) factor) ∧
    (∀ a x, factor () (update a x) = update a (factor () x)) ∧
    Module.finrank ℝ ((Σ _ : Unit, X) → ℝ) = Fintype.card X := by
  exact ⟨identity_oneHotCode_injective X, fun _ _ => rfl, by simp⟩

end ComposableWitnessGeometry.OneHotFactorDimension

#print axioms ComposableWitnessGeometry.OneHotFactorDimension.exists_positive_separating_factor
#print axioms ComposableWitnessGeometry.OneHotFactorDimension.weightedOneHot_factorial_dimension_bound
#print axioms ComposableWitnessGeometry.OneHotFactorDimension.identity_oneHotCode_injective
#print axioms ComposableWitnessGeometry.OneHotFactorDimension.identity_oneHotCode_contract
