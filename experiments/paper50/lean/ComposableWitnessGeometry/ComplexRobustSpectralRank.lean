import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Complex Hermitian quadratic-form rank transfer

The Fourier compression used by the comparison-grid arguments is naturally a
complex Hermitian matrix.  `Matrix.PosDef` cannot be used for that matrix
directly, since the complex numbers do not carry an order.  This file records
the corresponding real-part positivity predicate and proves the selected
subspace rank bound from a direct quadratic-form error estimate.

No operator-norm or eigenvalue perturbation theorem is needed.  The selected
matrix is positive definite in the Hermitian sense, hence its `mulVec` is
injective and its complex rank is full.
-/

namespace ComposableWitnessGeometry.ComplexRobustSpectralRank

open Matrix
open scoped BigOperators ComplexConjugate

/-- Hermitian positive semidefiniteness expressed by the real part of the
complex quadratic form.  This is the ordered-field-free replacement for
`Matrix.PosSemidef` over `ℂ`. -/
def ComplexPosSemidef {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧
    ∀ z : ι → ℂ, 0 ≤ ((star z) ⬝ᵥ (A *ᵥ z)).re

/-- Strict Hermitian positivity in the real part of the quadratic form. -/
def ComplexPosDef {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧
    ∀ ⦃z : ι → ℂ⦄, z ≠ 0 → 0 < ((star z) ⬝ᵥ (A *ᵥ z)).re

lemma ComplexPosDef.isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : ComplexPosDef A) : IsUnit A := by
  classical
  by_contra hA_unit
  obtain ⟨a, b, hab⟩ := Function.not_injective_iff.mp <|
    Matrix.mulVec_injective_iff_isUnit.not.mpr hA_unit
  have hne : a - b ≠ 0 := by
    simp [sub_eq_zero, hab.2]
  have hzero : A *ᵥ (a - b) = 0 := by
    simp [Matrix.mulVec_sub, hab.1]
  have hpositive := hA.2 hne
  simp [hzero] at hpositive

private lemma complexPosDef_of_quadratic_form_error
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hhermitian : A.IsHermitian)
    (lambda : ι → ℝ) (threshold error : ℝ)
    (_herror_nonneg : 0 ≤ error) (hgap : error < threshold)
    (hlambda : ∀ j, threshold ≤ lambda j)
    (happrox : ∀ x : ι → ℂ,
      abs (((star x) ⬝ᵥ (A *ᵥ x)).re -
          ∑ j : ι, lambda j * Complex.normSq (x j)) ≤
        error * (∑ j : ι, Complex.normSq (x j))) :
    ComplexPosDef A := by
  refine ⟨hhermitian, ?_⟩
  intro x hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    funext j
    exact h j
  have hnorm : 0 < ∑ j : ι, Complex.normSq (x j) := by
    apply Finset.sum_pos'
      (fun j _ => Complex.normSq_nonneg (x j))
    exact ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  have hdiag : threshold * (∑ j : ι, Complex.normSq (x j)) ≤
      ∑ j : ι, lambda j * Complex.normSq (x j) := by
    calc
      threshold * (∑ j : ι, Complex.normSq (x j)) =
          ∑ j : ι, threshold * Complex.normSq (x j) := by rw [Finset.mul_sum]
      _ ≤ ∑ j : ι, lambda j * Complex.normSq (x j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hlambda j) (Complex.normSq_nonneg (x j))
  have herror := happrox x
  have herror_lower :
      -error * (∑ j : ι, Complex.normSq (x j)) ≤
        ((star x) ⬝ᵥ (A *ᵥ x)).re -
          ∑ j : ι, lambda j * Complex.normSq (x j) := by
    simpa [neg_mul] using (abs_le.mp herror).1
  have hthreshold : 0 < threshold - error := by linarith
  have hpositive : 0 < (threshold - error) *
      (∑ j : ι, Complex.normSq (x j)) := mul_pos hthreshold hnorm
  nlinarith

/-- Complex Hermitian rank transfer for a selected coordinate family.

The approximation is stated using the real part of the Hermitian quadratic
form.  The selected matrix is then strictly positive definite whenever the
diagonal lower bound exceeds the error. -/
theorem complex_rank_ge_card_of_quadratic_form_error_of_selected_hermitian
    {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J]
    (A : Matrix ι ι ℂ) (embed : J → ι)
    (lambda : ι → ℝ) (threshold error : ℝ)
    (herror_nonneg : 0 ≤ error) (hgap : error < threshold)
    (hlambda : ∀ j, threshold ≤ lambda (embed j))
    (hhermitian : (A.submatrix embed embed).IsHermitian)
    (happrox : ∀ x : J → ℂ,
      abs (((star x) ⬝ᵥ ((A.submatrix embed embed) *ᵥ x)).re -
          ∑ j : J, lambda (embed j) * Complex.normSq (x j)) ≤
        error * (∑ j : J, Complex.normSq (x j))) :
    Fintype.card J ≤ A.rank := by
  classical
  let restricted := A.submatrix embed embed
  have hposDef : ComplexPosDef restricted := by
    exact complexPosDef_of_quadratic_form_error restricted hhermitian
      (fun j => lambda (embed j)) threshold error herror_nonneg hgap
      (fun j => hlambda j) happrox
  have hrestricted_rank : restricted.rank = Fintype.card J := by
    exact Matrix.rank_of_isUnit restricted hposDef.isUnit
  have hrank_le : restricted.rank ≤ A.rank :=
    Matrix.rank_submatrix_le A embed embed
  rw [hrestricted_rank] at hrank_le
  exact hrank_le

/-- The same interface with the Hermitian hypothesis exposed at the ambient
matrix level.  This is convenient for Fourier Gram matrices, whose selected
submatrices inherit Hermitian symmetry by restriction. -/
theorem complex_rank_ge_card_of_quadratic_form_error_of_hermitian
    {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (embed : J → ι)
    (_hembed : Function.Injective embed)
    (lambda : ι → ℝ) (threshold error : ℝ)
    (herror_nonneg : 0 ≤ error) (hgap : error < threshold)
    (hlambda : ∀ j, threshold ≤ lambda (embed j))
    (happrox : ∀ x : J → ℂ,
      abs (((star x) ⬝ᵥ ((A.submatrix embed embed) *ᵥ x)).re -
          ∑ j : J, lambda (embed j) * Complex.normSq (x j)) ≤
        error * (∑ j : J, Complex.normSq (x j))) :
    Fintype.card J ≤ A.rank := by
  exact complex_rank_ge_card_of_quadratic_form_error_of_selected_hermitian A embed lambda threshold error
    herror_nonneg hgap hlambda (hA.submatrix embed) happrox

/-- Complex Hermitian rank transfer for a positive-semidefinite ambient
matrix.  The selected submatrix inherits Hermitian symmetry, and the direct
quadratic-form error hypothesis makes it strictly positive definite. -/
theorem complex_rank_ge_card_of_quadratic_form_error
    {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J]
    (A : Matrix ι ι ℂ) (hA : ComplexPosSemidef A) (embed : J → ι)
    (_hembed : Function.Injective embed)
    (lambda : ι → ℝ) (threshold error : ℝ)
    (herror_nonneg : 0 ≤ error) (hgap : error < threshold)
    (hlambda : ∀ j, threshold ≤ lambda (embed j))
    (happrox : ∀ x : J → ℂ,
      abs (((star x) ⬝ᵥ ((A.submatrix embed embed) *ᵥ x)).re -
          ∑ j : J, lambda (embed j) * Complex.normSq (x j)) ≤
        error * (∑ j : J, Complex.normSq (x j))) :
    Fintype.card J ≤ A.rank := by
  exact complex_rank_ge_card_of_quadratic_form_error_of_selected_hermitian
    A embed lambda threshold error herror_nonneg hgap hlambda
    (hA.1.submatrix embed) happrox

end ComposableWitnessGeometry.ComplexRobustSpectralRank

#print axioms ComposableWitnessGeometry.ComplexRobustSpectralRank.complex_rank_ge_card_of_quadratic_form_error
