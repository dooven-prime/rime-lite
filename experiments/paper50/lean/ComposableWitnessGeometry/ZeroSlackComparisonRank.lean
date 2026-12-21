import ComposableWitnessGeometry.QuantitativeComparisonRank

/-! Exact comparison invariance needs positive slice energy, not a uniform
energy budget. The interaction order therefore need not be halved. -/

namespace ComposableWitnessGeometry.ZeroSlackComparisonRank

open Matrix
open WitnessGeometry.ComparisonGramRank
open WitnessGeometry.ProductVariance (slicePoint)
open ComposableWitnessGeometry.QuantitativeCenteredSlice
open ComposableWitnessGeometry.ComparisonCompressionTrace
open ComposableWitnessGeometry.RobustComparisonGrid

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype β]

theorem card_width_lower_bound_of_gap_and_exact_comparison
    (X : Matrix (Grid ι) β ℝ) (g : ℝ) (hg : 0 < g)
    (hball : ∀ x, (∑ j, (X x j) ^ 2) ≤ 1)
    (hgap : ∀ x y, x ≠ y → g ≤ squaredDistance X x y)
    (hcomparison : ∀ x y u v, comparison x y = comparison u v →
      squaredDistance X x y = squaredDistance X u v) :
    2 ^ (⌈(3 * g / 8) * Fintype.card ι⌉₊ + 1) - 1 ≤ Fintype.card β := by
  classical
  let r := Fintype.card ι
  let b : ℝ := 3 * g / 8
  let order := ⌈b * r⌉₊
  have hr : (0 : ℝ) < r := by exact_mod_cast Fintype.card_pos
  have hb : 0 < b := by dsimp [b]; positivity
  have horder : 0 < order := Nat.ceil_pos.mpr (by positivity)
  have hceil : ((order - 1 : ℕ) : ℝ) < b * r := by
    apply Nat.lt_ceil.mp
    change order - 1 < order
    omega
  have hsize : ((order - 1 : ℕ) : ℝ) < 3 * Fintype.card ι * g / 8 := by
    dsimp [b, r] at hceil ⊢
    nlinarith
  let v : ℝ := (3 * Fintype.card ι * g / 8 - ((order - 1 : ℕ) : ℝ)) /
    ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι)
  have hv : 0 < v := by
    dsimp [v]
    exact div_pos (sub_pos.mpr hsize) (by positivity)
  obtain ⟨T, outside, hT, henergy⟩ :=
    exists_quantitative_centered_slice_of_gap X g order horder hsize hball hgap
  let Y : Matrix (Grid T) β ℝ := fun x j => X (slicePoint T outside x) j
  let M : ℝ := (4 : ℝ) ^ Fintype.card T
  have hTcard : Fintype.card T = T.card := by simp
  have horderT : order ≤ Fintype.card T := hTcard.symm ▸ hT
  let : Nonempty T := Fintype.card_pos_iff.mp (horder.trans_le horderT)
  have hM : 0 < M := by dsimp [M]; positivity
  have htrace : M ^ 2 * v ≤ ∑ p, (modeCompression Y p p).re := by
    rw [show (∑ p, (modeCompression Y p p).re) =
        M * ∑ x, ∑ j, Complex.normSq (centeredArray Y x j) from
      modeCompression_trace_eq_centered_energy Y]
    rw [show (∑ x, ∑ j, Complex.normSq (centeredArray Y x j)) =
        centeredSliceEnergy X T outside from (centeredSliceEnergy_eq_centeredArray X T outside).symm]
    have henergy' : M * v ≤ centeredSliceEnergy X T outside := by
      simpa only [M, v, hTcard] using henergy
    calc
      M ^ 2 * v = M * (M * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy' hM.le
  have hsliceVariation : ∀ x y u w, comparison x y = comparison u w →
      |squaredDistance Y x y - squaredDistance Y u w| ≤ 8 * (0 : ℝ) := by
    intro x y u w hc
    have heq : squaredDistance Y x y = squaredDistance Y u w := by
      apply hcomparison
      funext i
      by_cases hi : i ∈ T
      · simpa [comparison, slicePoint, hi] using congrFun hc ⟨i, hi⟩
      · simp [comparison, slicePoint, hi]
    simp [heq]
  have hstrict : 8 * (0 : ℝ) * M ^ 2 <
      (M ^ 2 * v) / (6 : ℝ) ^ Fintype.card T := by
    simp only [mul_zero, zero_mul]
    positivity
  have hrank := centeredArray_rank_lower_bound_of_trace_mass Y 0 (M ^ 2 * v)
    le_rfl hsliceVariation (mul_pos (by positivity) hv) htrace hstrict
  change 2 ^ (order + 1) - 1 ≤ Fintype.card β
  exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1).trans
    (hrank.trans (Matrix.rank_le_card_width _))

end

end ComposableWitnessGeometry.ZeroSlackComparisonRank

#print axioms ComposableWitnessGeometry.ZeroSlackComparisonRank.card_width_lower_bound_of_gap_and_exact_comparison
