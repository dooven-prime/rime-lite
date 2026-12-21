import ComposableWitnessGeometry.QuantitativeAntipodalSupport
import ComposableWitnessGeometry.ComplexRobustSpectralRank

/-!
# Antipodal spectral support to complex rank

This file is the model-independent assembly step for the robust comparison
argument.  A shifted ideal spectrum is assumed to satisfy the three-valued
midpoint and antipodal hypotheses.  The combinatorial support theorem then
supplies a finite family of modes, and the complex Hermitian quadratic-form
rank transfer turns that family into a rank lower bound.

No Fourier matrix, comparison grid, or Euclidean realization is used here.
-/

namespace ComposableWitnessGeometry.RobustComparisonGramRank

open scoped BigOperators ComplexConjugate
open Matrix
open ComposableWitnessGeometry.QuantitativeAntipodalSupport
open ComposableWitnessGeometry.ComplexRobustSpectralRank

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_ge_antipodal_support_of_quadratic_form_error
    (A : Matrix (Point ι) (Point ι) ℂ)
    (hA : ComplexPosSemidef A)
    (lambda : Point ι → ℝ) (delta v : ℝ)
    (hdelta : 0 ≤ delta) (hv : 0 < v)
    (hmid : Midpoint (fun p => lambda p + delta))
    (hnonneg : ∀ p, 0 ≤ lambda p + delta)
    (heven : ∀ signs,
      lambda (corner (opposite signs)) + delta =
        lambda (corner signs) + delta)
    (hmass : v ≤ ∑ p : Point ι, (lambda p + delta))
    (hgap : 2 * delta < v / (6 : ℝ) ^ Fintype.card ι)
    (happrox : ∀ z : {p : Point ι //
        v / (6 : ℝ) ^ Fintype.card ι ≤ lambda p + delta} → ℂ,
      abs (((star z) ⬝ᵥ
          ((A.submatrix (fun p => p.1) (fun p => p.1)) *ᵥ z)).re -
          ∑ p, lambda p.1 * Complex.normSq (z p)) ≤
        delta * (∑ p, Complex.normSq (z p))) :
    2 ^ (Fintype.card ι + 1) - 1 ≤ A.rank := by
  classical
  let f : Point ι → ℝ := fun p => lambda p + delta
  let J := {p : Point ι // v / (6 : ℝ) ^ Fintype.card ι ≤ f p}
  let embed : J → Point ι := fun p => p.1
  have hsupport :
      2 ^ (Fintype.card ι + 1) - 1 ≤ Fintype.card J := by
    change 2 ^ (Fintype.card ι + 1) - 1 ≤
      Fintype.card {p : Point ι // v / (6 : ℝ) ^ Fintype.card ι ≤ f p}
    exact antipodal_support_bound (ι := ι) (fun p => lambda p + delta)
      hmid hnonneg heven v hv (by simpa [f] using hmass)
  have hthreshold : delta < v / (6 : ℝ) ^ Fintype.card ι - delta := by
    linarith
  have hlambda : ∀ j : J,
      v / (6 : ℝ) ^ Fintype.card ι - delta ≤ lambda (embed j) := by
    intro j
    have hj := j.property
    dsimp [f, embed] at hj ⊢
    linarith
  have hEmbed : Function.Injective embed := by
    intro a b hab
    apply Subtype.ext
    exact hab
  have hrank := complex_rank_ge_card_of_quadratic_form_error
    A hA embed hEmbed lambda (v / (6 : ℝ) ^ Fintype.card ι - delta) delta
    hdelta hthreshold hlambda (by simpa [embed] using happrox)
  exact hsupport.trans hrank

end

end ComposableWitnessGeometry.RobustComparisonGramRank

#print axioms
  ComposableWitnessGeometry.RobustComparisonGramRank.rank_ge_antipodal_support_of_quadratic_form_error
