import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The four-point strict comparison operators in the Fourier basis. -/

namespace WitnessGeometry.ComparisonFourier

open Matrix Complex

noncomputable section

abbrev Axis := Fin 4

/-- Orthogonal removal of the constant coordinate. -/
def center : Matrix Axis Axis ℂ := fun i j =>
  ((if i.val = j.val then (1 : ℝ) else 0) - 1 / 4 : ℝ)

/-- The strict comparison matrix. Rows are the first argument of the comparison. -/
def upper : Matrix Axis Axis ℂ :=
  !![0, 1, 1, 1;
     0, 0, 1, 1;
     0, 0, 0, 1;
     0, 0, 0, 0]

theorem upper_apply (i j : Axis) : upper i j = if i < j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem center_apply (i j : Axis) :
    center i j = (if i = j then 1 else 0) - 1 / 4 := by
  by_cases h : i = j
  · subst j
    norm_num [center]
  · have hval : i.val ≠ j.val := fun e => h (Fin.ext e)
    norm_num [center, h, hval]

def skew : Matrix Axis Axis ℂ := center * (upper - upperᵀ) * center

/-- Columns are the constant, positive, alternating, and negative Fourier modes. -/
def fourier : Matrix Axis Axis ℂ :=
  !![1, 1, 1, 1;
     1, I, -1, -I;
     1, -1, 1, -1;
     1, -I, -1, I]

def centerSpectrum : Axis → ℂ := ![0, 1, 1, 1]

def skewSpectrum : Axis → ℂ := ![0, I, 0, -I]

def upperSpectrum : Axis → ℂ := fun i => (skewSpectrum i - centerSpectrum i) / 2

def lowerSpectrum : Axis → ℂ := fun i => (-skewSpectrum i - centerSpectrum i) / 2

set_option linter.unusedSimpArgs false in
theorem fourier_adjoint_mul : fourierᴴ * fourier = 4 • (1 : Matrix Axis Axis ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [fourier, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Matrix.smul_apply]

set_option linter.unusedSimpArgs false in
theorem center_mul_fourier : center * fourier = fourier * diagonal centerSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [center, centerSpectrum, fourier, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.diagonal_apply, Fin.succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, div_eq_mul_inv,
      Matrix.sub_apply]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
theorem skew_mul_fourier : skew * fourier = fourier * diagonal skewSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [skew, upper, center, skewSpectrum, fourier, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, div_eq_mul_inv, Matrix.sub_apply]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
theorem upper_mul_fourier :
    (center * upper * center) * fourier = fourier * diagonal upperSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [upper, center, upperSpectrum, skewSpectrum, centerSpectrum, fourier,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.diagonal_apply, Fin.succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.div_re, Complex.div_im, Complex.normSq_apply, Matrix.sub_apply]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
theorem lower_mul_fourier :
    (center * upperᵀ * center) * fourier = fourier * diagonal lowerSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [upper, center, lowerSpectrum, skewSpectrum, centerSpectrum, fourier,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.diagonal_apply, Fin.succ,
      Matrix.transpose_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Matrix.sub_apply]

/-- Three comparison factors after coordinate centering. -/
def factor : Ordering → Matrix Axis Axis ℂ
  | .eq => center
  | .lt => center * upper * center
  | .gt => center * upperᵀ * center

def factorSpectrum : Ordering → Axis → ℂ
  | .eq => centerSpectrum
  | .lt => upperSpectrum
  | .gt => lowerSpectrum

theorem factor_mul_fourier (o : Ordering) :
    factor o * fourier = fourier * diagonal (factorSpectrum o) := by
  cases o
  · exact upper_mul_fourier
  · exact center_mul_fourier
  · exact lower_mul_fourier

private theorem factor_congr_fourier (o : Ordering) :
    fourierᴴ * factor o * fourier = diagonal (fun i => 4 * factorSpectrum o i) := by
  rw [Matrix.mul_assoc, factor_mul_fourier, ← Matrix.mul_assoc, fourier_adjoint_mul]
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases h : i = j <;> simp [h, nsmul_eq_mul]

def modeIndex : Option Bool → Axis
  | none => 2
  | some true => 1
  | some false => 3

def modeValue : Option Bool → ℂ
  | none => 0
  | some b => if b then 1 else -1

def affineSymbol (o : Ordering) (z : ℂ) : ℂ :=
  match o with
  | .eq => 1
  | .lt => (-1 + I * z) / 2
  | .gt => (-1 - I * z) / 2

private theorem modeIndex_injective : Function.Injective modeIndex := by
  change ∀ i j, modeIndex i = modeIndex j → i = j
  decide

theorem factorSpectrum_mode (o : Ordering) (b : Option Bool) :
    factorSpectrum o (modeIndex b) = affineSymbol o (modeValue b) := by
  cases o with
  | lt =>
    rcases b with _ | b
    · change (0 - 1 : ℂ) / 2 = (-1 + I * 0) / 2
      ring
    · cases b
      · change (-I - 1) / 2 = (-1 + I * (-1)) / 2
        ring
      · change (I - 1) / 2 = (-1 + I * 1) / 2
        ring
  | eq =>
    rcases b with _ | b
    · rfl
    · cases b <;> rfl
  | gt =>
    rcases b with _ | b
    · change (-0 - 1 : ℂ) / 2 = (-1 - I * 0) / 2
      ring
    · cases b
      · change (-(-I) - 1) / 2 = (-1 - I * (-1)) / 2
        ring
      · change (-I - 1) / 2 = (-1 - I * 1) / 2
        ring

/-- Only the three mean-zero modes, with parameter values 0, +1, and -1. -/
def centeredModes : Matrix Axis (Option Bool) ℂ := fourier.submatrix id modeIndex

theorem centeredModes_adjoint_mul :
    centeredModesᴴ * centeredModes = 4 • (1 : Matrix (Option Bool) (Option Bool) ℂ) := by
  calc
    _ = (fourierᴴ * fourier).submatrix modeIndex modeIndex := by ext; rfl
    _ = _ := by
      rw [fourier_adjoint_mul]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        modeIndex_injective.eq_iff]

set_option linter.unusedSimpArgs false in
theorem centeredModes_mul_adjoint : centeredModes * centeredModesᴴ = 4 • center := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [centeredModes, fourier, center, modeIndex, Matrix.mul_apply, Fintype.sum_option,
      Fintype.univ_bool, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Matrix.smul_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]

theorem center_adjoint : centerᴴ = center := by
  ext i j
  simp [center, eq_comm]

set_option linter.unusedSimpArgs false in
theorem center_mul_center : center * center = center := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [center, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem sum_center_row (i : Axis) : (∑ j, center i j) = 0 := by
  simp only [center_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

theorem sum_center_col (j : Axis) : (∑ i, center i j) = 0 := by
  convert sum_center_row j using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst j
    rfl
  · simp [center_apply, h, Ne.symm h]

theorem centeredModes_compression (o : Ordering) :
    centeredModesᴴ * factor o * centeredModes =
      diagonal (fun b => 4 * affineSymbol o (modeValue b)) := by
  calc
    _ = (fourierᴴ * factor o * fourier).submatrix modeIndex modeIndex := by
      ext i j
      rfl
    _ = _ := by
      rw [factor_congr_fourier]
      ext i j
      rw [Matrix.submatrix_apply]
      by_cases h : i = j
      · subst j
        simp [factorSpectrum_mode]
      · rw [Matrix.diagonal_apply_ne _ (fun e => h (modeIndex_injective e)),
            Matrix.diagonal_apply_ne _ h]

section Tensor

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entrywise definition of the tensor product, also for rectangular modes. -/
def tensor {m n : Type*} (A : ι → Matrix m n ℂ) : Matrix (ι → m) (ι → n) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tensor_mul {m n p : Type*} [Fintype n] (A : ι → Matrix m n ℂ)
    (B : ι → Matrix n p ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, tensor, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [DecidableEq ι] in
theorem tensor_conjTranspose {m n : Type*} (A : ι → Matrix m n ℂ) :
    (tensor A)ᴴ = tensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [Matrix.conjTranspose_apply, tensor]

omit [DecidableEq ι] in
theorem tensor_diagonal {m : Type*} [DecidableEq m] [∀ x y : ι → m, Decidable (x = y)]
    (a : ι → m → ℂ) :
    tensor (fun i => diagonal (a i)) = diagonal (fun x => ∏ i, a i (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensor]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- Simultaneous diagonalization of tensor comparison factors on the
fully centered Fourier modes. -/
theorem tensor_centeredModes_compression (o : ι → Ordering) :
    (tensor (fun _ : ι => centeredModes))ᴴ * tensor (fun i => factor (o i)) *
        tensor (fun _ : ι => centeredModes) =
      diagonal (fun z : ι → Option Bool => ∏ i, 4 * affineSymbol (o i) (modeValue (z i))) := by
  rw [tensor_conjTranspose, tensor_mul, tensor_mul]
  simp_rw [centeredModes_compression]
  exact tensor_diagonal _

theorem tensor_centeredModes_adjoint_mul :
    (tensor (fun _ : ι => centeredModes))ᴴ * tensor (fun _ : ι => centeredModes) =
      ((4 : ℂ) ^ Fintype.card ι) • (1 : Matrix (ι → Option Bool) (ι → Option Bool) ℂ) := by
  rw [tensor_conjTranspose, tensor_mul]
  simp_rw [centeredModes_adjoint_mul]
  ext x y
  simp only [tensor, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    have hp : (∏ j, (1 : Matrix (Option Bool) (Option Bool) ℂ) (x j) (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hp, h]

theorem tensor_centeredModes_mul_adjoint :
    tensor (fun _ : ι => centeredModes) * (tensor (fun _ : ι => centeredModes))ᴴ =
      ((4 : ℂ) ^ Fintype.card ι) • tensor (fun _ : ι => center) := by
  rw [tensor_conjTranspose, tensor_mul]
  simp_rw [centeredModes_mul_adjoint]
  ext x y
  simp only [tensor, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

omit [DecidableEq ι] in
theorem tensor_center_adjoint :
    (tensor (fun _ : ι => center))ᴴ = tensor (fun _ : ι => center) := by
  simp only [tensor_conjTranspose, center_adjoint]

theorem tensor_center_idempotent :
    tensor (fun _ : ι => center) * tensor (fun _ : ι => center) =
      tensor (fun _ : ι => center) := by
  simp only [tensor_mul, center_mul_center]

theorem tensor_center_row_sum [Nonempty ι] (x : ι → Axis) :
    (∑ y, tensor (fun _ : ι => center) x y) = 0 := by
  unfold tensor
  rw [← Fintype.prod_sum (κ := fun _ : ι => Axis) (fun i j => center (x i) j)]
  simp [sum_center_row]

theorem tensor_center_col_sum [Nonempty ι] (y : ι → Axis) :
    (∑ x, tensor (fun _ : ι => center) x y) = 0 := by
  unfold tensor
  rw [← Fintype.prod_sum (κ := fun _ : ι => Axis) (fun i j => center j (y i))]
  simp [sum_center_col]

end Tensor

end

end WitnessGeometry.ComparisonFourier
