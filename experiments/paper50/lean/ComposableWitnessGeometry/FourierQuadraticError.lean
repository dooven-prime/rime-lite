import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Direct unnormalised Fourier quadratic-form error

An entrywise bound for a matrix error gives a quadratic-form bound with the
squared-modulus norm. An orthogonal compression theorem below preserves the
full unnormalised `M^2` scale.
-/

namespace ComposableWitnessGeometry.FourierQuadraticError

open Matrix
open scoped BigOperators ComplexConjugate

noncomputable section

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]

/-- An entrywise matrix error bounds the real part of its quadratic form by
the matrix size times the squared-modulus norm of the vector. -/
theorem quadratic_form_error_of_entrywise
    (H : Matrix ι ι ℂ) (x : ι → ℂ) (delta : ℝ)
    (hdelta : 0 ≤ delta)
    (hentry : ∀ i j, ‖H i j‖ ≤ delta) :
    |((star x) ⬝ᵥ (H *ᵥ x)).re| ≤
      delta * (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (x i) := by
  classical
  have hform : (star x) ⬝ᵥ (H *ᵥ x) =
      ∑ i, ∑ j, star (x i) * H i j * x j := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hterm (i j : ι) :
      ‖star (x i) * H i j * x j‖ ≤ delta * ‖x i‖ * ‖x j‖ := by
    calc
      ‖star (x i) * H i j * x j‖ = ‖x i‖ * (‖H i j‖ * ‖x j‖) := by
        rw [norm_mul, norm_mul, norm_star]
        ring
      _ ≤ ‖x i‖ * (delta * ‖x j‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg _)) (norm_nonneg _)
      _ = delta * ‖x i‖ * ‖x j‖ := by ring
  have hnorm :
      ‖∑ i, ∑ j, star (x i) * H i j * x j‖ ≤
        delta * (∑ i, ‖x i‖) ^ 2 := by
    calc
      ‖∑ i, ∑ j, star (x i) * H i j * x j‖ ≤
          ∑ i, ‖∑ j, star (x i) * H i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖star (x i) * H i j * x j‖ := by
        apply Finset.sum_le_sum
        intro i hi
        exact norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, delta * ‖x i‖ * ‖x j‖ := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact hterm i j
      _ = delta * (∑ i, ‖x i‖) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        ring
  have hcs : (∑ i, ‖x i‖) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (x i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (s := (Finset.univ : Finset ι)) (fun _ => (1 : ℝ)) (fun i => ‖x i‖)
    simpa [Complex.normSq_eq_norm_sq] using h
  calc
    |((star x) ⬝ᵥ (H *ᵥ x)).re| ≤ ‖(star x) ⬝ᵥ (H *ᵥ x)‖ :=
      Complex.abs_re_le_norm _
    _ = ‖∑ i, ∑ j, star (x i) * H i j * x j‖ := by rw [hform]
    _ ≤ delta * (∑ i, ‖x i‖) ^ 2 := hnorm
    _ ≤ delta * ((Fintype.card ι : ℝ) * ∑ i, Complex.normSq (x i)) :=
      mul_le_mul_of_nonneg_left hcs hdelta
    _ = _ := by ring

/-- Entrywise error `delta` survives an unnormalised isometric compression
with column Gram matrix `M • 1`, at scale `delta * M^2`. -/
theorem compressed_quadratic_form_error_of_entrywise
    (H : Matrix ι ι ℂ) (V : Matrix ι J ℂ) (z : J → ℂ)
    (M delta : ℝ) (hdelta : 0 ≤ delta)
    (hcard : (Fintype.card ι : ℝ) = M)
    (horth : Vᴴ * V = (M : ℂ) • (1 : Matrix J J ℂ))
    (hentry : ∀ i j, ‖H i j‖ ≤ delta) :
    |((star z) ⬝ᵥ (((Vᴴ * H * V) *ᵥ z))).re| ≤
      delta * M ^ 2 * ∑ j, Complex.normSq (z j) := by
  classical
  let x : ι → ℂ := V *ᵥ z
  have hcompress : (star z) ⬝ᵥ ((Vᴴ * H * V) *ᵥ z) =
      (star x) ⬝ᵥ (H *ᵥ x) := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.vecMul_vecMul]
  have hmassComplex : (star z) ⬝ᵥ ((Vᴴ * V) *ᵥ z) =
      (M : ℂ) * ((star z) ⬝ᵥ z) := by
    rw [horth]
    simp [dotProduct, Matrix.mulVec, Matrix.one_apply, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc]
  have hmassRaw : (star x) ⬝ᵥ x =
      (M : ℂ) * ((star z) ⬝ᵥ z) := by
    calc
      (star x) ⬝ᵥ x = (star z) ⬝ᵥ ((Vᴴ * V) *ᵥ z) := by
        simp only [x, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = _ := hmassComplex
  have hmass : ∑ i, Complex.normSq (x i) =
      M * ∑ j, Complex.normSq (z j) := by
    have hreal := congrArg Complex.re hmassRaw
    simpa [dotProduct, Complex.star_def, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_apply] using hreal
  have hbase := quadratic_form_error_of_entrywise H x delta hdelta hentry
  rw [← hcompress] at hbase
  rw [hmass, hcard] at hbase
  calc
    |((star z) ⬝ᵥ ((Vᴴ * H * V) *ᵥ z)).re| ≤
        delta * M * (M * ∑ j, Complex.normSq (z j)) := hbase
    _ = delta * M ^ 2 * ∑ j, Complex.normSq (z j) := by ring

end

end ComposableWitnessGeometry.FourierQuadraticError

#print axioms ComposableWitnessGeometry.FourierQuadraticError.quadratic_form_error_of_entrywise
#print axioms ComposableWitnessGeometry.FourierQuadraticError.compressed_quadratic_form_error_of_entrywise
