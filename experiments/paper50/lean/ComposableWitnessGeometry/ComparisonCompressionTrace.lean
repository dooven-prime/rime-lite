import WitnessGeometry.ComparisonGramRank

/-!
# Fourier compression mass and centered energy

The Fourier columns and Gram matrix remain at the XLIX unnormalised scale.
The compression trace is exactly `4^|ι|` times the squared Frobenius energy
of the fully centered array.
-/

namespace ComposableWitnessGeometry.ComparisonCompressionTrace

open Matrix
open WitnessGeometry.ComparisonGramRank
open scoped BigOperators ComplexConjugate

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

omit [Fintype β] in
theorem projection_mul_centeredArray (X : Matrix (Grid ι) β ℝ) :
    projection ι * centeredArray X = centeredArray X := by
  unfold centeredArray
  rw [← Matrix.mul_assoc]
  have hP : projection ι * projection ι = projection ι :=
    WitnessGeometry.ComparisonFourier.tensor_center_idempotent
  rw [hP]

theorem projection_mul_gram (X : Matrix (Grid ι) β ℝ) :
    projection ι * gram X = gram X := by
  unfold gram
  rw [← Matrix.mul_assoc, projection_mul_centeredArray]

/-- Exact unnormalised trace identity, with complex squared moduli. -/
theorem modeCompression_trace_eq_centered_energy
    (X : Matrix (Grid ι) β ℝ) :
    (∑ p : ι → Option Bool,
      (((modes ι)ᴴ * gram X * modes ι) p p).re) =
      (4 : ℝ) ^ Fintype.card ι *
        ∑ x : Grid ι, ∑ j : β, Complex.normSq (centeredArray X x j) := by
  classical
  have hU : modes ι * (modes ι)ᴴ =
      ((4 : ℂ) ^ Fintype.card ι) • projection ι :=
    WitnessGeometry.ComparisonFourier.tensor_centeredModes_mul_adjoint
  have htrace : ((modes ι)ᴴ * gram X * modes ι).trace =
      (4 : ℂ) ^ Fintype.card ι * (gram X).trace := by
    calc
      _ = (modes ι * (modes ι)ᴴ * gram X).trace :=
        Matrix.trace_mul_cycle _ _ _
      _ = (((4 : ℂ) ^ Fintype.card ι) • gram X).trace := by
        rw [hU, Matrix.smul_mul, projection_mul_gram]
      _ = _ := by rw [Matrix.trace_smul]; rfl
  have hgram : ((gram X).trace).re =
      ∑ x : Grid ι, ∑ j : β, Complex.normSq (centeredArray X x j) := by
    simp only [Matrix.trace, diag, Complex.re_sum, gram, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro j _
    change ((centeredArray X x j) * (starRingEnd ℂ) (centeredArray X x j)).re = _
    simpa using congrArg Complex.re (Complex.mul_conj (centeredArray X x j))
  have hre := congrArg Complex.re htrace
  have hpow : (4 : ℂ) ^ Fintype.card ι =
      (((4 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by norm_cast
  rw [hpow, Complex.re_ofReal_mul, hgram] at hre
  simpa [Matrix.trace, diag, Complex.re_sum] using hre

end

end ComposableWitnessGeometry.ComparisonCompressionTrace

#print axioms
  ComposableWitnessGeometry.ComparisonCompressionTrace.modeCompression_trace_eq_centered_energy
