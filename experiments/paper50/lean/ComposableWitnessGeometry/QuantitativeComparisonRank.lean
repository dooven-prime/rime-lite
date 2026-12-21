import ComposableWitnessGeometry.QuantitativeCenteredSlice
import ComposableWitnessGeometry.RobustComparisonGrid

/-! A literal slice inherits comparison error without any change of scale.
Its centered energy supplies the trace mass for the robust rank theorem. -/

namespace ComposableWitnessGeometry.QuantitativeComparisonRank

open Matrix
open WitnessGeometry.ComparisonGramRank
open WitnessGeometry.ProductVariance (slicePoint)
open ComposableWitnessGeometry.QuantitativeCenteredSlice
open ComposableWitnessGeometry.ComparisonCompressionTrace
open ComposableWitnessGeometry.RobustComparisonGrid

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype β]

/-- Quantitative rank obstruction for any separated four-point product whose
squared distances vary by at most `8 * epsilon` within each comparison class. -/
theorem card_width_lower_bound_of_gap_and_variation
    (X : Matrix (Grid ι) β ℝ) (g epsilon : ℝ) (hg : 0 < g)
    (hepsilon : 0 ≤ epsilon)
    (hbudget : epsilon ≤ (3 * g / 8) / (32 * (12 : ℝ) ^ Fintype.card ι))
    (hball : ∀ x, (∑ j, (X x j) ^ 2) ≤ 1)
    (hgap : ∀ x y, x ≠ y → g ≤ squaredDistance X x y)
    (hvariation : ∀ x y u v, comparison x y = comparison u v →
      |squaredDistance X x y - squaredDistance X u v| ≤ 8 * epsilon) :
    2 ^ (⌈(3 * g / 8) * Fintype.card ι / 2⌉₊ + 1) - 1 ≤ Fintype.card β := by
  classical
  let r := Fintype.card ι
  let b : ℝ := 3 * g / 8
  let order := ⌈b * r / 2⌉₊
  let v : ℝ := b / (2 : ℝ) ^ (r + 1)
  have hr : (0 : ℝ) < r := by exact_mod_cast Fintype.card_pos
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have horder : 0 < order := Nat.ceil_pos.mpr (by positivity)
  have hceil : ((order - 1 : ℕ) : ℝ) < b * r / 2 := by
    apply Nat.lt_ceil.mp
    change order - 1 < order
    omega
  have hsize : ((order - 1 : ℕ) : ℝ) < 3 * Fintype.card ι * g / 8 := by
    change ((order - 1 : ℕ) : ℝ) < 3 * r * g / 8
    dsimp [b] at hceil
    nlinarith [mul_pos hr hg]
  have hmass : v ≤ (3 * Fintype.card ι * g / 8 - ((order - 1 : ℕ) : ℝ)) /
      ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι) := by
    apply (le_div_iff₀ (by positivity)).2
    change v * ((r : ℝ) * 2 ^ r) ≤ 3 * r * g / 8 - ((order - 1 : ℕ) : ℝ)
    have hcancel : v * ((r : ℝ) * 2 ^ r) = b * r / 2 := by
      dsimp [v]
      rw [pow_succ]
      field_simp
    rw [hcancel]
    dsimp [b] at hceil ⊢
    linarith
  obtain ⟨T, outside, hT, henergy⟩ :=
    exists_quantitative_centered_slice_of_gap X g order horder hsize hball hgap
  let Y : Matrix (Grid T) β ℝ := fun x j => X (slicePoint T outside x) j
  let M : ℝ := (4 : ℝ) ^ Fintype.card T
  have hTcard : Fintype.card T = T.card := by simp
  have hTr : Fintype.card T ≤ r := hTcard.trans_le (Finset.card_le_univ T)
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
      simpa only [M, hTcard] using
        (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (4 : ℝ) ^ T.card)).trans henergy
    calc
      M ^ 2 * v = M * (M * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy' hM.le
  have hsliceVariation : ∀ x y u w, comparison x y = comparison u w →
      |squaredDistance Y x y - squaredDistance Y u w| ≤ 8 * epsilon := by
    intro x y u w hc
    apply hvariation
    funext i
    by_cases hi : i ∈ T
    · simpa [comparison, slicePoint, hi] using congrFun hc ⟨i, hi⟩
    · simp [comparison, slicePoint, hi]
  have hsmall : 8 * epsilon < v / (6 : ℝ) ^ Fintype.card T := by
    have h6pos : 0 < (6 : ℝ) ^ r := by positivity
    calc
      8 * epsilon ≤ 8 * (b / (32 * (12 : ℝ) ^ r)) := by
        exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = v / (2 * (6 : ℝ) ^ r) := by
        dsimp [v]
        rw [show (12 : ℝ) = 2 * 6 by norm_num, mul_pow, pow_succ (2 : ℝ)]
        field_simp
        norm_num
      _ < v / (6 : ℝ) ^ r := div_lt_div_of_pos_left hv h6pos (by linarith)
      _ ≤ v / (6 : ℝ) ^ Fintype.card T :=
        div_le_div_of_nonneg_left hv.le (by positivity) (pow_le_pow_right₀ (by norm_num) hTr)
  have hstrict : 8 * epsilon * M ^ 2 < (M ^ 2 * v) / (6 : ℝ) ^ Fintype.card T := by
    rw [mul_div_assoc, mul_comm (8 * epsilon)]
    exact mul_lt_mul_of_pos_left hsmall (by positivity)
  have hrank := centeredArray_rank_lower_bound_of_trace_mass Y epsilon (M ^ 2 * v)
    hepsilon hsliceVariation (mul_pos (by positivity) hv) htrace hstrict
  change 2 ^ (order + 1) - 1 ≤ Fintype.card β
  exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1).trans
    (hrank.trans (Matrix.rank_le_card_width _))

end

end ComposableWitnessGeometry.QuantitativeComparisonRank

#print axioms ComposableWitnessGeometry.QuantitativeComparisonRank.card_width_lower_bound_of_gap_and_variation
