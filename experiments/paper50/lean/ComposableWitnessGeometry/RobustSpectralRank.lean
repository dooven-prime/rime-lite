import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Rank from a positive quadratic-form restriction

This is the matrix interface needed after a robust spectral-support argument
has identified a family of Fourier modes. It avoids an eigenvalue perturbation
theorem: strict positivity on an injected coordinate subspace already gives a
rank lower bound.
-/

namespace ComposableWitnessGeometry.RobustSpectralRank

open Matrix
open scoped BigOperators

/-- A positive-semidefinite matrix has rank at least the size of any injected
coordinate family on which its quadratic form is a sufficiently accurate
approximation to a diagonal form bounded below by `threshold`.

The error hypothesis is stated directly on the restricted quadratic form. An
operator-norm estimate is one way to establish this hypothesis, but is not
needed by the rank argument itself. -/
theorem rank_ge_card_of_quadratic_form_error
    {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (embed : J → ι) (_hembed : Function.Injective embed)
    (lambda : ι → ℝ) (threshold error : ℝ)
    (_herror_nonneg : 0 ≤ error)
    (hgap : error < threshold)
    (hlambda : ∀ j, threshold ≤ lambda (embed j))
    (happrox : ∀ x : J → ℝ,
      |(x ⬝ᵥ ((A.submatrix embed embed) *ᵥ x)) -
          ∑ j : J, lambda (embed j) * x j ^ 2| ≤
        error * ∑ j : J, x j ^ 2) :
    Fintype.card J ≤ A.rank := by
  classical
  let restricted := A.submatrix embed embed
  have hrestricted : restricted.PosSemidef := by
    exact hA.submatrix embed
  have hposDef : restricted.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hrestricted.isHermitian
    intro x hx
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      funext j
      exact h j
    have hnorm : 0 < ∑ j : J, x j ^ 2 := by
      apply Finset.sum_pos'
        (fun j _ => sq_nonneg (x j))
      exact ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
    have hdiag : threshold * (∑ j : J, x j ^ 2) ≤
        ∑ j : J, lambda (embed j) * x j ^ 2 := by
      calc
        threshold * (∑ j : J, x j ^ 2) =
            ∑ j : J, threshold * x j ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ j : J, lambda (embed j) * x j ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_right (hlambda j) (sq_nonneg (x j))
    have herror := happrox x
    have herror_lower :
        -error * (∑ j : J, x j ^ 2) ≤
          (x ⬝ᵥ (restricted *ᵥ x)) -
            ∑ j : J, lambda (embed j) * x j ^ 2 :=
      by simpa [restricted, neg_mul] using (abs_le.mp herror).1
    have hquad : 0 < x ⬝ᵥ (restricted *ᵥ x) := by
      have hthreshold : 0 < threshold - error := by linarith
      have hpositive : 0 < (threshold - error) *
          (∑ j : J, x j ^ 2) := mul_pos hthreshold hnorm
      nlinarith
    exact hquad
  have hrestricted_rank : restricted.rank = Fintype.card J := by
    exact Matrix.rank_of_isUnit restricted hposDef.isUnit
  have hrank_le : restricted.rank ≤ A.rank :=
    Matrix.rank_submatrix_le A embed embed
  rw [hrestricted_rank] at hrank_le
  exact hrank_le

end ComposableWitnessGeometry.RobustSpectralRank

#print axioms ComposableWitnessGeometry.RobustSpectralRank.rank_ge_card_of_quadratic_form_error
