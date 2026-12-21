import ActualGrid.ActualRelaxedComparisonGrid
import ComposableWitnessGeometry.QuantitativeComparisonRank
import WitnessGeometry.FiniteEuclideanPacking

/-! Finite lower bounds for the closed-ball joint contract on the actual
XLVIII quotient. The comparison-grid rank is an adjustable input. -/

namespace ComposableWitnessGeometry.ActualRelaxedRankBound

open ComposableWitnessGeometry.ActualFactorialContexts
open ComposableWitnessGeometry.ActualRelaxedDimension
open ComposableWitnessGeometry.ActualRelaxedExistence
open ComposableWitnessGeometry.RelaxedJointDimension
open ComposableWitnessGeometry.QuantitativeComparisonRank
open WitnessGeometry.ActualComparisonGrid (exists_actual_comparison_grid)
open WitnessGeometry.ComparisonGramRank
open HistoryContextAlgebra

noncomputable section

variable {n r d : ℕ} [NeZero n]

/-- For each grid rank with four sites per block, a single common right
summary bounds comparison error and gives an explicit robust rank bound. -/
theorem actual_relaxed_right_embedding_rank_lower_bound
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (hr : 2 ≤ r) (room : 4 * r ≤ n)
    (s epsilon : ℝ) (hs : 0 < s) (hepsilon : 0 ≤ epsilon)
    (hbudget : epsilon ≤ (3 * s ^ 2 / 8) / (32 * (12 : ℝ) ^ r))
    (E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d))
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hgap : ∀ ⦃x y⦄, x ≠ y → s ^ 2 ≤ dist (E x) (E y) ^ 2)
    (hcontract : ∀ x x' y,
      dist (E (actualMul F hn x y)) (E (actualMul F hn x' y)) ^ 2 ≤
        (1 + epsilon) ^ 2 * dist (E x) (E x') ^ 2) :
    2 ^ (⌈(3 * s ^ 2 / 8) * r / 2⌉₊ + 1) - 1 ≤ d := by
  classical
  let : NeZero r := ⟨by omega⟩
  obtain ⟨label, L, G, hG⟩ := exists_actual_comparison_grid F hn hr room
  let X : Matrix (Grid (Fin r)) (Fin d) ℝ := fun x j => (E (G.state x)).ofLp j
  have hdist (x y : Grid (Fin r)) :
      squaredDistance X x y = dist (E (G.state x)) (E (G.state y)) ^ 2 := by
    rw [squaredDistance, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hXball (x : Grid (Fin r)) : (∑ j, (X x j) ^ 2) ≤ 1 := by
    change (∑ j, ((E (G.state x)).ofLp j) ^ 2) ≤ 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    simpa using pow_le_pow_left₀ (norm_nonneg (E (G.state x))) (hball (G.state x)) 2
  have hXgap (x y : Grid (Fin r)) (hxy : x ≠ y) : s ^ 2 ≤ squaredDistance X x y := by
    rw [hdist]
    exact hgap (fun h => hxy (hG h))
  have hXvariation (x y u v : Grid (Fin r)) (hc : comparison x y = comparison u v) :
      |squaredDistance X x y - squaredDistance X u v| ≤ 8 * epsilon := by
    rw [hdist, hdist]
    exact ActualRelaxedComparisonGrid.actual_comparison_distance_variation_of_right
      F hn epsilon hepsilon E hball hcontract room hn G hc
  simpa using card_width_lower_bound_of_gap_and_variation
    X (s ^ 2) epsilon (by positivity) hepsilon (by simpa using hbudget) hXball hXgap hXvariation

theorem actual_relaxed_code_rank_lower_bound
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (hr : 2 ≤ r) (room : 4 * r ≤ n)
    (s epsilon : ℝ) (hs : 0 < s) (hepsilon : 0 ≤ epsilon)
    (hbudget : epsilon ≤ (3 * s ^ 2 / 8) / (32 * (12 : ℝ) ^ r))
    (hcode : RelaxedJointCode (actualMul F hn) s epsilon d) :
    2 ^ (⌈(3 * s ^ 2 / 8) * r / 2⌉₊ + 1) - 1 ≤ d := by
  obtain ⟨E, _, hball, hgap, hcontract⟩ := hcode
  apply actual_relaxed_right_embedding_rank_lower_bound F hn hr room
    s epsilon hs hepsilon hbudget E hball hgap
  intro x x' y
  simpa using hcontract x x' y y

/-- Apply the finite grid bound to the attained minimum, including at zero
slack. No conditional Fourier mass or spectrum premise is needed. -/
theorem actualRelaxedJointDimension_rank_lower_bound
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (hr : 2 ≤ r) (room : 4 * r ≤ n)
    (s epsilon : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (hepsilon : 0 ≤ epsilon)
    (hbudget : epsilon ≤ (3 * s ^ 2 / 8) / (32 * (12 : ℝ) ^ r)) :
    2 ^ (⌈(3 * s ^ 2 / 8) * r / 2⌉₊ + 1) - 1 ≤
      actualRelaxedJointDimension F hn s epsilon :=
  actual_relaxed_code_rank_lower_bound F hn hr room s epsilon hs hepsilon hbudget
    (actualRelaxedJointDimension_attained F hn s epsilon hsq hepsilon)

/-- Static packing applies to the same attained minimum at every nonnegative
slack; it does not require any grid-budget inequality. -/
theorem actual_embedding_packing_lower_bound
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s)
    (E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d))
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hgap : ∀ ⦃x y⦄, x ≠ y → s ^ 2 ≤ dist (E x) (E y) ^ 2) :
    ⌈Real.log (actualSummaryCard F) / Real.log (1 + 2 / s)⌉₊ ≤ d := by
  classical
  have hcardpos : 0 < actualSummaryCard F := by
    rw [actualSummaryCard_formula F hn]
    have := Nat.factorial_pos n
    omega
  let : Finite (ActualMinimalSummary F) := (Nat.card_pos_iff.mp hcardpos).2
  let : Fintype (ActualMinimalSummary F) := Fintype.ofFinite _
  let : Nonempty (ActualMinimalSummary F) := ⟨wordSummary F []⟩
  have hdist x y (hxy : x ≠ y) : s ≤ dist (E x) (E y) := by
    have h := hgap hxy
    by_contra! hlt
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt dist_nonneg (by decide))
  have h := WitnessGeometry.FiniteEuclideanPacking.ceil_log_card_le_of_family E hs hball hdist
  simpa [actualSummaryCard] using h

theorem actualRelaxedJointDimension_packing_lower_bound
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s epsilon : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (hepsilon : 0 ≤ epsilon) :
    ⌈Real.log (actualSummaryCard F) / Real.log (1 + 2 / s)⌉₊ ≤
      actualRelaxedJointDimension F hn s epsilon := by
  obtain ⟨E, _, hball, hgap, _⟩ :=
    actualRelaxedJointDimension_attained F hn s epsilon hsq hepsilon
  exact actual_embedding_packing_lower_bound F hn s hs E hball hgap

end

end ComposableWitnessGeometry.ActualRelaxedRankBound

#print axioms ComposableWitnessGeometry.ActualRelaxedRankBound.actual_relaxed_code_rank_lower_bound
#print axioms ComposableWitnessGeometry.ActualRelaxedRankBound.actualRelaxedJointDimension_rank_lower_bound
#print axioms ComposableWitnessGeometry.ActualRelaxedRankBound.actualRelaxedJointDimension_packing_lower_bound
