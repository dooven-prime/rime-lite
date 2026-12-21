import ComposableWitnessGeometry.RelaxedJointExistence
import ActualGrid.ActualFactorialContexts
import QuotientCounting

/-!
# Positive-slack realization of the actual XLVIII summary carrier

This is the finite-cardinality adapter for the model-independent construction
in `RelaxedJointExistence`.  The carrier and its chronological product come
from the frozen XLVIII summary quotient.  The bit budget is the published
XLIX bound from `ActualRankBudget`.

The result is deliberately a code-point statement.  It does not claim an
associative or unital extension of the product to the whole Euclidean ball.
-/

namespace ComposableWitnessGeometry.ActualRelaxedExistence

open ComposableWitnessGeometry.RelaxedJointExistence
open ComposableWitnessGeometry.ActualFactorialContexts
open ComposableWitnessGeometry.RelaxedJointMetric
open HistoryContextAlgebra

noncomputable section

variable {n : ℕ} [NeZero n]

/-- The same binary budget used by the XLIX actual rank-budget adapter. -/
def actualBitBudget (n : ℕ) : ℕ := (n + 1) * (Nat.clog 2 n + 1)

def actualSummaryCard (F : Finset (ZMod n)) : ℕ :=
  Nat.card (ActualMinimalSummary F)

theorem actualSummaryCard_formula
    (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    actualSummaryCard F = n.factorial + ∑ s : VisibleRank n,
      (n.factorial / s.val.factorial) * (s.val * Nat.choose n s.val) := by
  rw [actualSummaryCard, ← Nat.card_congr (contextQuotientEquivActualMinimal F hn)]
  exact card_logContextQuotient F hn

theorem actualSummaryCard_le_bitBudget
    (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    actualSummaryCard F ≤ 2 ^ actualBitBudget n := by
  classical
  have hs : (∑ s : VisibleRank n, Nat.choose n s.val) ≤ 2 ^ n := by
    have ht : (Finset.Icc 2 n : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro i hi
      have hi' := (Finset.mem_Icc.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    change (∑ s ∈ (Finset.Icc 2 n).attach, Nat.choose n s.val) ≤ 2 ^ n
    rw [Finset.sum_attach, ← Nat.sum_range_choose]
    exact Finset.sum_le_sum_of_subset ht
  have hformula := actualSummaryCard_formula F hn
  have hrough : actualSummaryCard F ≤ n.factorial * (1 + n * 2 ^ n) := by
    rw [hformula, Nat.mul_add, Nat.mul_one]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ s : VisibleRank n, (n.factorial * n) * Nat.choose n s.val := by
        apply Finset.sum_le_sum
        intro s _
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.div_le_self _ _)
          (Nat.mul_le_mul_right _ (Finset.mem_Icc.mp s.property).2)
      _ = (n.factorial * n) * ∑ s : VisibleRank n, Nat.choose n s.val := by
        rw [Finset.mul_sum]
      _ ≤ (n.factorial * n) * 2 ^ n :=
        Nat.mul_le_mul_left (n.factorial * n) hs
      _ = n.factorial * (n * 2 ^ n) := by rw [Nat.mul_assoc]
  have hp : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hbase : 1 ≤ n * 2 ^ n := by
    have : 0 < n * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
    omega
  calc
    actualSummaryCard F ≤ n.factorial * (1 + n * 2 ^ n) := hrough
    _ ≤ n ^ n * (2 * (n * 2 ^ n)) :=
      Nat.mul_le_mul n.factorial_le_pow (by omega)
    _ ≤ (2 ^ Nat.clog 2 n) ^ n *
        (2 * (2 ^ Nat.clog 2 n * 2 ^ n)) := by
      gcongr
    _ = 2 ^ actualBitBudget n := by
      have htwo (k : ℕ) : 2 * 2 ^ k = 2 ^ (k + 1) := by
        rw [pow_succ, Nat.mul_comm]
      rw [actualBitBudget, ← pow_mul, ← pow_add, htwo, ← pow_add]
      congr 1
      ring

/-- The actual summary carrier admits a finite exact one-hot realization.
This supplies feasibility at zero metric slack independently of the
positive-slack construction. -/
theorem exists_actual_exact_joint_code
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation : ℝ) (hsep_sq : separation ^ 2 ≤ 2) :
    ∃ E : ActualMinimalSummary F →
        EuclideanSpace ℝ (Fin (actualSummaryCard F)),
      Function.Injective E ∧
      (∀ x, ‖E x‖ ≤ 1) ∧
      (∀ ⦃x y⦄, x ≠ y →
        separation ^ 2 ≤ dist (E x) (E y) ^ 2) ∧
      (∀ x x' y y',
        dist (E (actualMul F hn x y)) (E (actualMul F hn x' y')) ^ 2 ≤
          dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2) := by
  classical
  have hcardpos : 0 < Nat.card (ActualMinimalSummary F) := by
    rw [← Nat.card_congr (contextQuotientEquivActualMinimal F hn),
      card_logContextQuotient F hn]
    have hf := Nat.factorial_pos n
    have hsum : 0 ≤ ∑ s : VisibleRank n,
        (n.factorial / s.val.factorial) * (s.val * Nat.choose n s.val) := Nat.zero_le _
    omega
  let : Finite (ActualMinimalSummary F) := (Nat.card_pos_iff.mp hcardpos).2
  let : Fintype (ActualMinimalSummary F) := Fintype.ofFinite _
  have hcard : Fintype.card (ActualMinimalSummary F) = actualSummaryCard F := by
    simp [actualSummaryCard]
  rw [← hcard]
  obtain ⟨E, hinj, hnorm, hseparation, hcontract⟩ :=
    exists_exact_one_hot_joint_realization (actualMul F hn) separation hsep_sq
  exact ⟨E, hinj, fun x => (hnorm x).le, hseparation, hcontract⟩

/-- Dimension used by the universal positive-slack construction on the actual
XLVIII carrier. -/
noncomputable def actualPositiveSlackDimension
    (n : ℕ) (separation epsilon : ℝ) : ℕ :=
  positiveSlackDimension (actualBitBudget n) separation epsilon

/-- The actual frozen summary product has an exact positive-slack code-point
realization in the explicit finite dimension. -/
theorem exists_actual_relaxed_joint_code
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation epsilon : ℝ) (hsep : 0 < separation)
    (hsep_sq : separation ^ 2 < 2) (heps : 0 < epsilon) :
    ∃ E : ActualMinimalSummary F →
        EuclideanSpace ℝ (Fin (actualPositiveSlackDimension n separation epsilon)),
      Function.Injective E ∧
      (∀ x, ‖E x‖ ^ 2 = 1) ∧
      (∀ x, ‖E x‖ = 1) ∧
      (∀ ⦃x y⦄, x ≠ y →
        separation ^ 2 ≤ dist (E x) (E y) ^ 2) ∧
      (∀ x x' y y',
        dist (E (actualMul F hn x y)) (E (actualMul F hn x' y')) ^ 2 ≤
          (1 + epsilon) ^ 2 *
            (dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2)) := by
  classical
  have hcardpos : 0 < Nat.card (ActualMinimalSummary F) := by
    rw [← Nat.card_congr (contextQuotientEquivActualMinimal F hn),
      card_logContextQuotient F hn]
    have hf := Nat.factorial_pos n
    have hsum : 0 ≤ ∑ s : VisibleRank n,
        (n.factorial / s.val.factorial) * (s.val * Nat.choose n s.val) := Nat.zero_le _
    omega
  let : Finite (ActualMinimalSummary F) := (Nat.card_pos_iff.mp hcardpos).2
  let : Fintype (ActualMinimalSummary F) := Fintype.ofFinite _
  have hcard : Fintype.card (ActualMinimalSummary F) ≤ 2 ^ actualBitBudget n :=
    by
      rw [← Nat.card_eq_fintype_card]
      exact actualSummaryCard_le_bitBudget F hn
  obtain ⟨E, hE⟩ := exists_relaxed_finite_algebra_code
    (X := ActualMinimalSummary F) (actualMul F hn) (actualBitBudget n) hcard
    separation epsilon hsep hsep_sq heps
  refine ⟨E, ?_⟩
  rcases hE with ⟨hinj, hnorm, hgap, hcontract, _⟩
  have hnorm' : ∀ x, ‖E x‖ = 1 := by
    intro x
    have hnonneg : 0 ≤ ‖E x‖ := norm_nonneg _
    nlinarith [hnorm x]
  exact ⟨hinj, hnorm, hnorm', hgap, hcontract⟩

end

end ComposableWitnessGeometry.ActualRelaxedExistence

#print axioms ComposableWitnessGeometry.ActualRelaxedExistence.exists_actual_relaxed_joint_code
