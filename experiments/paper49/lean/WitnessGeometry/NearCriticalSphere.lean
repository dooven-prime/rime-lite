import WitnessGeometry.CriticalGramBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Radial normalization for finite near-critical point families. -/

namespace WitnessGeometry.NearCriticalSphere

open Matrix
open scoped BigOperators

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

private def rowVector (X : Matrix ι β ℝ) (i : ι) : EuclideanSpace ℝ β :=
  WithLp.toLp 2 (X i)

omit [Fintype ι] [DecidableEq ι] in
private theorem row_norm_sq (X : Matrix ι β ℝ) (i : ι) :
    ‖rowVector X i‖ ^ 2 = ∑ k, (X i k) ^ 2 := by
  simpa [rowVector] using EuclideanSpace.real_norm_sq_eq (rowVector X i)

omit [Fintype ι] [DecidableEq ι] in
private theorem row_distance_sq (X : Matrix ι β ℝ) (i j : ι) :
    ‖rowVector X i - rowVector X j‖ ^ 2 = ∑ k, (X i k - X j k) ^ 2 := by
  simpa [rowVector] using EuclideanSpace.real_norm_sq_eq (rowVector X i - rowVector X j)

private def radialScale (X : Matrix ι β ℝ) (i : ι) : ℝ :=
  1 / ‖rowVector X i‖

private def radialMatrix (X : Matrix ι β ℝ) : Matrix ι β ℝ :=
  diagonal (radialScale X) * X

private def radialGram (X : Matrix ι β ℝ) : Matrix ι ι ℝ :=
  radialMatrix X * (radialMatrix X)ᵀ

omit [DecidableEq ι] in
private theorem gram_posSemidef {X : Matrix ι β ℝ} :
    (X * Xᵀ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_mul_conjTranspose_self X
  · intro v
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [← Matrix.vecMul_transpose]
    have hsum : 0 ≤ ∑ k, (Matrix.vecMul v X k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa [dotProduct, pow_two] using hsum

omit [DecidableEq ι] in
private theorem radial_rows_nonzero
    (X : Matrix ι β ℝ) (q : ℝ) (hq_lt_half : q < 1 / 2)
    (hcard : 2 ≤ Fintype.card ι)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2)
    (i : ι) : rowVector X i ≠ 0 := by
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) i
  have hij : i ≠ j := Ne.symm hji
  intro hi
  have hdist := row_distance_sq X i j
  rw [hi, zero_sub, norm_neg, row_norm_sq] at hdist
  have hg := hgap i j hij
  have hunitj := hunit j
  have hq : 1 < 2 * (1 - q) := by linarith
  nlinarith

omit [DecidableEq ι] in
private theorem radial_rows_norm_pos
    (X : Matrix ι β ℝ) (q : ℝ) (hq_lt_half : q < 1 / 2)
    (hcard : 2 ≤ Fintype.card ι)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2)
    (i : ι) : 0 < ‖rowVector X i‖ :=
  norm_pos_iff.mpr (radial_rows_nonzero X q hq_lt_half hcard hunit hgap i)

private theorem radial_matrix_entry (X : Matrix ι β ℝ) (i : ι) (k : β) :
    radialMatrix X i k = radialScale X i * X i k := by
  simp [radialMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem radial_gram_entry (X : Matrix ι β ℝ) (i j : ι) :
    radialGram X i j = radialScale X i * radialScale X j *
      (∑ k, X i k * X j k) := by
  rw [radialGram, Matrix.mul_apply]
  calc
    _ = ∑ k, (radialScale X i * X i k) * (radialScale X j * X j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [radial_matrix_entry, Matrix.transpose_apply, radial_matrix_entry]
    _ = ∑ k, (radialScale X i * radialScale X j) * (X i k * X j k) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [Finset.mul_sum]

private theorem radial_gram_diag_eq_one
    (X : Matrix ι β ℝ) (q : ℝ) (hq_lt_half : q < 1 / 2)
    (hcard : 2 ≤ Fintype.card ι)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2)
    (i : ι) : radialGram X i i = 1 := by
  rw [radial_gram_entry]
  have hnormpos := radial_rows_norm_pos X q hq_lt_half hcard hunit hgap i
  have hsum : (∑ k, X i k * X i k) = ‖rowVector X i‖ ^ 2 := by
    calc
      _ = ∑ k, (X i k) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := (row_norm_sq X i).symm
  rw [hsum]
  dsimp [radialScale]
  field_simp

private theorem radial_gram_offdiag_upper
    (X : Matrix ι β ℝ) (q : ℝ) (_hq_nonneg : 0 ≤ q) (hq_lt_half : q < 1 / 2)
    (hcard : 2 ≤ Fintype.card ι)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2)
    {i j : ι} (hij : i ≠ j) : radialGram X i j ≤ q := by
  rw [radial_gram_entry]
  let a := ‖rowVector X i‖
  let b := ‖rowVector X j‖
  have ha_pos : 0 < a := by dsimp [a]; exact radial_rows_norm_pos X q hq_lt_half hcard hunit hgap i
  have hb_pos : 0 < b := by dsimp [b]; exact radial_rows_norm_pos X q hq_lt_half hcard hunit hgap j
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hb_nonneg : 0 ≤ b := le_of_lt hb_pos
  have ha_sq : a ^ 2 ≤ 1 := by
    have h := hunit i
    rw [← row_norm_sq X i] at h
    dsimp [a]
    exact h
  have hb_sq : b ^ 2 ≤ 1 := by
    have h := hunit j
    rw [← row_norm_sq X j] at h
    dsimp [b]
    exact h
  have ha_le_one : a ≤ 1 := (sq_le_sq₀ ha_nonneg (by norm_num)).mp (by nlinarith [ha_sq])
  have hb_le_one : b ≤ 1 := (sq_le_sq₀ hb_nonneg (by norm_num)).mp (by nlinarith [hb_sq])
  have hab : a * b ≤ 1 := by
    calc
      a * b ≤ 1 * 1 := mul_le_mul ha_le_one hb_le_one hb_nonneg (by norm_num)
      _ = 1 := by ring
  have hprod : a ^ 2 + b ^ 2 - 2 * q * (a * b) ≤ 2 * (1 - q) := by
    have hquad : a ^ 2 + b ^ 2 - a * b ≤ 1 := by
      have h1 : a ^ 2 ≤ a := by nlinarith [ha_sq, ha_nonneg, ha_le_one]
      have h2 : b ^ 2 ≤ b := by nlinarith [hb_sq, hb_nonneg, hb_le_one]
      have h3 : a + b - a * b ≤ 1 := by
        have hm := mul_nonneg (by linarith : 0 ≤ 1 - a) (by linarith : 0 ≤ 1 - b)
        nlinarith
      nlinarith
    have hcoef : 0 ≤ 1 - 2 * q := by linarith
    calc
      a ^ 2 + b ^ 2 - 2 * q * (a * b) =
          (a ^ 2 + b ^ 2 - a * b) + (1 - 2 * q) * (a * b) := by ring
      _ ≤ 1 + (1 - 2 * q) := by nlinarith [mul_le_mul_of_nonneg_left hab hcoef]
      _ = 2 * (1 - q) := by ring
  have hdist_expand :
      (∑ k, (X i k - X j k) ^ 2) =
        (∑ k, (X i k) ^ 2) + (∑ k, (X j k) ^ 2) -
          2 * (∑ k, X i k * X j k) := by
    calc
      _ = ∑ k, ((X i k) ^ 2 + (X j k) ^ 2 - 2 * (X i k * X j k)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hgap' := hgap i j hij
  rw [hdist_expand] at hgap'
  have ha2 : a ^ 2 = ∑ k, (X i k) ^ 2 := by dsimp [a]; exact row_norm_sq X i
  have hb2 : b ^ 2 = ∑ k, (X j k) ^ 2 := by dsimp [b]; exact row_norm_sq X j
  rw [← ha2, ← hb2] at hgap'
  have hinner : ∑ k, X i k * X j k ≤ q * (a * b) := by
    nlinarith [hprod, hgap']
  have hscale : radialScale X i * radialScale X j = 1 / (a * b) := by
    dsimp [radialScale, a, b]
    field_simp
  rw [hscale]
  have hdiv : (∑ k, X i k * X j k) / (a * b) ≤ q :=
    (div_le_iff₀ (mul_pos ha_pos hb_pos)).2 hinner
  simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

/-- Radial normalization preserves the Gram rank and turns any unit-ball
family with squared gap `2 * (1 - q)` into a unit-sphere Gram matrix whose
off-diagonal entries are at most `q`, for `q < 1/2`. -/
theorem finite_family_dimension_lower_bound_near_critical
    (X : Matrix ι β ℝ) (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_lt_half : q < 1 / 2)
    (hcard : 2 ≤ Fintype.card ι)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2) :
    (Fintype.card ι : ℝ) / (2 + q * ((Fintype.card ι : ℝ) - 2)) ≤
      (Fintype.card β : ℝ) := by
  let D : Matrix ι ι ℝ := diagonal (radialScale X)
  let Y : Matrix ι β ℝ := radialMatrix X
  let H : Matrix ι ι ℝ := radialGram X
  have hY : Y = D * X := rfl
  have hDdet : D.det ≠ 0 := by
    change (Matrix.diagonal (radialScale X)).det ≠ 0
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hpos := radial_rows_norm_pos X q hq_lt_half hcard hunit hgap i
    dsimp [radialScale]
    exact one_div_ne_zero (norm_ne_zero_iff.mpr
      (radial_rows_nonzero X q hq_lt_half hcard hunit hgap i))
  have hDunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hDdet
  have hH : H = Y * Yᵀ := by rfl
  have hHpsd : H.PosSemidef := by
    rw [hH]
    exact gram_posSemidef
  have hHdiag : ∀ i, H i i = 1 := by
    intro i
    simpa [H] using radial_gram_diag_eq_one X q hq_lt_half hcard hunit hgap i
  have hHupper : ∀ i j, i ≠ j → H i j ≤ q := by
    intro i j hij
    change radialGram X i j ≤ q
    exact radial_gram_offdiag_upper X q hq_nonneg hq_lt_half hcard hunit hgap hij
  have hHlower : ∀ i j, i ≠ j → -1 ≤ H i j := by
    intro i j hij
    have habs := CriticalGramBound.posSemidef_entry_abs_le_one H hHpsd
      (fun i => by simp [hHdiag i]) i j
    rw [abs_le] at habs
    exact habs.1
  have hSphere := CriticalGramBound.unit_sphere_gram_rank_lower_bound H hHpsd q
    hq_nonneg hq_lt_half hcard hHdiag hHlower hHupper
  have hcongruence : H.rank = (X * Xᵀ).rank := by
    have hleft : (D * (X * Xᵀ)).rank = (X * Xᵀ).rank :=
      Matrix.rank_mul_eq_right_of_isUnit_det D (X * Xᵀ) hDunit
    have hright : ((D * (X * Xᵀ)) * D).rank = (D * (X * Xᵀ)).rank :=
      Matrix.rank_mul_eq_left_of_isUnit_det D (D * (X * Xᵀ)) hDunit
    have hmatrix : H = (D * (X * Xᵀ)) * D := by
      rw [hH, hY]
      rw [Matrix.transpose_mul]
      have hDt : Dᵀ = D := by simp [D, diagonal_transpose]
      rw [hDt]
      simp only [Matrix.mul_assoc]
    rw [hmatrix, hright, hleft]
  have hdimension : (X * Xᵀ).rank ≤ Fintype.card β := by
    exact (Matrix.rank_mul_le_left X Xᵀ).trans (Matrix.rank_le_card_width X)
  have hrankLe : H.rank ≤ Fintype.card β := by
    rw [hcongruence]
    exact hdimension
  exact hSphere.trans (by exact_mod_cast hrankLe)

/-- At the orthogonality threshold, a finite unit-ball family with pairwise
squared distance at least two needs dimension at least `ceil(N / 2)`. -/
theorem finite_family_dimension_lower_bound_at_orthogonality
    (X : Matrix ι β ℝ) (hcard : 2 ≤ Fintype.card ι)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 ≤ ∑ k, (X i k - X j k) ^ 2) :
    (Fintype.card ι + 1) / 2 ≤ Fintype.card β := by
  have hreal := finite_family_dimension_lower_bound_near_critical
    X 0 (by norm_num) (by norm_num) hcard hunit (by
      intro i j hij
      simpa using hgap i j hij)
  have hnat : Fintype.card ι ≤ 2 * Fintype.card β := by
    have hreal' : (Fintype.card ι : ℝ) / 2 ≤ (Fintype.card β : ℝ) := by
      simpa using hreal
    exact_mod_cast (by nlinarith [hreal'] :
      (Fintype.card ι : ℝ) ≤ 2 * (Fintype.card β : ℝ))
  omega

end

end WitnessGeometry.NearCriticalSphere
