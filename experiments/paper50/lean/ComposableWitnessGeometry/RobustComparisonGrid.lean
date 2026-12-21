import ComposableWitnessGeometry.ApproximateComparisonFourier
import ComposableWitnessGeometry.RobustComparisonGramRank
import ComposableWitnessGeometry.ComparisonSpectrumMidpoint
import ComposableWitnessGeometry.ComparisonCompressionTrace

/-!
# Robust rank transfer for an unnormalised comparison-grid compression

This module is the assembly interface between the Fourier comparison estimate
and the antipodal support argument.  The total compression mass remains an
explicit premise so the downstream theorem can be used independently of a
slice-to-trace estimate.
-/

namespace ComposableWitnessGeometry.RobustComparisonGrid

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder
open ComposableWitnessGeometry.ApproximateComparisonFourier
open WitnessGeometry.ComparisonGramRank
open ComposableWitnessGeometry.QuantitativeAntipodalSupport
open ComposableWitnessGeometry.ComplexRobustSpectralRank
open ComposableWitnessGeometry.ComparisonSpectrumMidpoint
open ComposableWitnessGeometry.ComparisonCompressionTrace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modeCompression {β : Type*} [Fintype β] (X : Matrix (Grid ι) β ℝ) :
    Matrix (ι → Option Bool) (ι → Option Bool) ℂ :=
  (modes ι)ᴴ * WitnessGeometry.ComparisonGramRank.gram X * modes ι

def canonicalSpectrum {β : Type*} [Fintype β] (X : Matrix (Grid ι) β ℝ) :
    Point ι → ℝ := fun p =>
      (WitnessGeometry.ComparisonGramRank.spectrum
        (canonicalCoefficient (WitnessGeometry.ComparisonGramRank.squaredDistance X))
        (WitnessGeometry.SpectralSupportRank.sample p)).re

def fourierErrorScale (epsilon : ℝ) : ℝ :=
  4 * epsilon * ((4 : ℝ) ^ Fintype.card ι) ^ 2

theorem canonicalSpectrum_shift_midpoint {β : Type*} [Fintype β]
    (X : Matrix (Grid ι) β ℝ) (epsilon : ℝ) :
    Midpoint (fun p => canonicalSpectrum X p + fourierErrorScale (ι := ι) epsilon) :=
  midpoint_add_const (canonicalSpectrum X)
    (spectrum_re_sample_midpoint (canonicalCoefficient (squaredDistance X)))
    (fourierErrorScale (ι := ι) epsilon)

private def selector {J : Type*} (embed : J → ι) : Matrix ι J ℂ :=
  fun i j => if i = embed j then 1 else 0

private theorem selector_compress {J : Type*} [Fintype J] [DecidableEq J]
    (embed : J → ι) (A : Matrix ι ι ℂ) :
    (selector embed)ᴴ * A * selector embed = A.submatrix embed embed := by
  classical
  ext j k
  simp [selector, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem selector_gram {J : Type*} [Fintype J] [DecidableEq J]
    (embed : J → ι) (hembed : Function.Injective embed) :
    (selector embed)ᴴ * selector embed = 1 := by
  classical
  ext j k
  by_cases hjk : j = k
  · subst k
    simp [selector, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hEmbed : embed j ≠ embed k := fun h => hjk (hembed h)
    simp [selector, Matrix.mul_apply, Matrix.conjTranspose_apply, hjk, hEmbed.symm]

private theorem selector_quadratic_form {J : Type*} [Fintype J] [DecidableEq J]
    (embed : J → ι) (A : Matrix ι ι ℂ) (z : J → ℂ) :
    (star z) ⬝ᵥ (((selector embed)ᴴ * A * selector embed) *ᵥ z) =
      (star (selector embed *ᵥ z)) ⬝ᵥ (A *ᵥ (selector embed *ᵥ z)) := by
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul]

private theorem quadratic_form_diagonal_real
    (lambda : ι → ℝ) (x : ι → ℂ) :
    ((star x) ⬝ᵥ
      (Matrix.diagonal (fun i => (lambda i : ℂ)) *ᵥ x)).re =
      ∑ i, lambda i * Complex.normSq (x i) := by
  simp only [dotProduct]
  rw [Complex.re_sum]
  simp only [Matrix.mulVec_diagonal, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  apply Finset.sum_congr rfl
  intro i hi
  have hre : ((star x) i).re = (x i).re := by
    change (starRingEnd ℂ (x i)).re = _
    exact Complex.conj_re _
  have him : ((star x) i).im = -(x i).im := by
    change (starRingEnd ℂ (x i)).im = _
    exact Complex.conj_im _
  rw [hre, him]
  ring

private theorem quadratic_form_diagonal_complex_re
    (lambda : ι → ℂ) (x : ι → ℂ) :
    ((star x) ⬝ᵥ
      (Matrix.diagonal lambda *ᵥ x)).re =
      ∑ i, (lambda i).re * Complex.normSq (x i) := by
  simp only [dotProduct]
  rw [Complex.re_sum]
  simp only [Matrix.mulVec_diagonal, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hre : ((star x) i).re = (x i).re := by
    change (starRingEnd ℂ (x i)).re = _
    exact Complex.conj_re _
  have him : ((star x) i).im = -(x i).im := by
    change (starRingEnd ℂ (x i)).im = _
    exact Complex.conj_im _
  rw [hre, him]
  ring

/-- A global quadratic-form approximation restricts to every injected
coordinate family with the same error and diagonal lower bounds. -/
theorem rank_ge_card_of_global_quadratic_form_error
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix ι ι ℂ) (hA : ComplexPosSemidef A)
    (embed : J → ι) (hembed : Function.Injective embed)
    (lambda : ι → ℝ) (threshold error : ℝ)
    (herror_nonneg : 0 ≤ error) (hgap : error < threshold)
    (hlambda : ∀ j, threshold ≤ lambda (embed j))
    (happrox : ∀ x : ι → ℂ,
      abs (((star x) ⬝ᵥ (A *ᵥ x)).re -
          ∑ i, lambda i * Complex.normSq (x i)) ≤
        error * (∑ i, Complex.normSq (x i))) :
    Fintype.card J ≤ A.rank := by
  classical
  let E := selector embed
  have hE := selector_compress embed A
  have hE' : Eᴴ * A * E = A.submatrix embed embed := by
    simpa [E] using hE
  have hgram := selector_gram embed hembed
  have hhermitian : (A.submatrix embed embed).IsHermitian := hA.1.submatrix embed
  have happrox' : ∀ z : J → ℂ,
      abs (((star z) ⬝ᵥ ((A.submatrix embed embed) *ᵥ z)).re -
          ∑ j, lambda (embed j) * Complex.normSq (z j)) ≤
        error * (∑ j, Complex.normSq (z j)) := by
    intro z
    let x : ι → ℂ := E *ᵥ z
    have hform := selector_quadratic_form embed A z
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (lambda i : ℂ))
    have hD := selector_compress embed D
    have hDdiag : D.submatrix embed embed =
        Matrix.diagonal (fun j => (lambda (embed j) : ℂ)) := by
      ext j k
      by_cases hjk : j = k
      · subst k
        simp [D, Matrix.diagonal]
      · have hEmbed : embed j ≠ embed k := fun h => hjk (hembed h)
        simp [D, Matrix.diagonal, hjk, hEmbed]
    have hdiag : ∑ i, lambda i * Complex.normSq (x i) =
        ∑ j, lambda (embed j) * Complex.normSq (z j) := by
      have hformD := selector_quadratic_form embed D z
      rw [hD, hDdiag] at hformD
      have hreal := congrArg Complex.re hformD
      calc
        ∑ i, lambda i * Complex.normSq (x i) =
            ((star (E *ᵥ z)) ⬝ᵥ (D *ᵥ (E *ᵥ z))).re := by
          simpa [x, E, D] using (quadratic_form_diagonal_real lambda (E *ᵥ z)).symm
        _ = ∑ j, lambda (embed j) * Complex.normSq (z j) := by
          simpa [D, quadratic_form_diagonal_real] using hreal.symm
    have hnorm : ∑ i, Complex.normSq (x i) =
        ∑ j, Complex.normSq (z j) := by
      have hformOne := selector_quadratic_form embed (1 : Matrix ι ι ℂ) z
      have hformOne' : (star z) ⬝ᵥ ((Eᴴ * E) *ᵥ z) =
          (star x) ⬝ᵥ x := by
        simpa [E, x, Matrix.mul_assoc, hgram] using hformOne
      rw [hgram] at hformOne'
      have hreal := congrArg Complex.re hformOne'
      simpa [dotProduct, Complex.normSq_apply] using hreal.symm
    have hform' : (star z) ⬝ᵥ ((Eᴴ * A * E) *ᵥ z) =
        (star x) ⬝ᵥ (A *ᵥ x) := by
      simpa [x, E] using hform
    have hglobal := happrox x
    calc
      |((star z) ⬝ᵥ ((A.submatrix embed embed) *ᵥ z)).re -
          ∑ j, lambda (embed j) * Complex.normSq (z j)| =
          |((star z) ⬝ᵥ ((Eᴴ * A * E) *ᵥ z)).re -
            ∑ j, lambda (embed j) * Complex.normSq (z j)| := by rw [hE']
      _ = |((star x) ⬝ᵥ (A *ᵥ x)).re -
            ∑ i, lambda i * Complex.normSq (x i)| := by
        rw [hform', hdiag]
      _ ≤ error * (∑ i, Complex.normSq (x i)) := hglobal
      _ = error * (∑ j, Complex.normSq (z j)) := by rw [hnorm]
  exact complex_rank_ge_card_of_quadratic_form_error_of_hermitian
    A hA.1 embed hembed lambda threshold error herror_nonneg hgap hlambda happrox'

/-! The previous theorem is the restriction bridge.  This wrapper adds the
antipodal support bookkeeping, while still leaving the spectral mass and
quadratic approximation as explicit mathematical inputs. -/
theorem rank_ge_antipodal_support_of_global_quadratic_form_error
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
    (happrox : ∀ z : (Point ι) → ℂ,
      abs (((star z) ⬝ᵥ (A *ᵥ z)).re -
          ∑ p, lambda p * Complex.normSq (z p)) ≤
        delta * (∑ p, Complex.normSq (z p))) :
    2 ^ (Fintype.card ι + 1) - 1 ≤ A.rank := by
  classical
  let f : Point ι → ℝ := fun p => lambda p + delta
  let J := {p : Point ι // v / (6 : ℝ) ^ Fintype.card ι ≤ f p}
  have hsupport :
      2 ^ (Fintype.card ι + 1) - 1 ≤ Fintype.card J := by
    change 2 ^ (Fintype.card ι + 1) - 1 ≤
      Fintype.card {p : Point ι // v / (6 : ℝ) ^ Fintype.card ι ≤ f p}
    exact antipodal_support_bound (ι := ι) (fun p => lambda p + delta)
      hmid hnonneg heven v hv (by simpa [f] using hmass)
  have hthreshold : delta < v / (6 : ℝ) ^ Fintype.card ι - delta := by
    linarith
  have hlambda : ∀ j : J,
      v / (6 : ℝ) ^ Fintype.card ι - delta ≤ lambda j.1 := by
    intro j
    have hj := j.property
    dsimp [f] at hj
    linarith
  have hrank := rank_ge_card_of_global_quadratic_form_error
    A hA (fun j : J => j.1) (by exact fun a b h => Subtype.ext h)
    lambda (v / (6 : ℝ) ^ Fintype.card ι - delta) delta
    hdelta hthreshold hlambda happrox
  exact hsupport.trans hrank

/-- The actual Fourier compression satisfies the antipodal robust-rank
conclusion once its trace has the required mass.  The midpoint condition is
the multiaffinity of the frozen comparison spectrum on the three-point
coordinate grid. -/
theorem centeredArray_rank_lower_bound_of_trace_mass
    [Nonempty ι] {β : Type*} [Fintype β]
    (X : Matrix (Grid ι) β ℝ) (epsilon V : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hvariation : ∀ x y u v,
      WitnessGeometry.ComparisonGramRank.comparison x y =
        WitnessGeometry.ComparisonGramRank.comparison u v →
      |WitnessGeometry.ComparisonGramRank.squaredDistance X x y -
        WitnessGeometry.ComparisonGramRank.squaredDistance X u v| ≤ 8 * epsilon)
    (hV : 0 < V)
    (htrace : V ≤ ∑ p : Point ι, ((modeCompression X) p p).re)
    (hgap : 8 * epsilon * ((4 : ℝ) ^ Fintype.card ι) ^ 2 <
      V / (6 : ℝ) ^ Fintype.card ι) :
    2 ^ (Fintype.card ι + 1) - 1 ≤
      (WitnessGeometry.ComparisonGramRank.centeredArray X).rank := by
  classical
  let A := modeCompression X
  let c := canonicalCoefficient (WitnessGeometry.ComparisonGramRank.squaredDistance X)
  let B := (modes ι)ᴴ * comparisonGram c * modes ι
  let lambda := canonicalSpectrum X
  let delta := fourierErrorScale (ι := ι) epsilon
  have hdelta : 0 ≤ delta := by
    dsimp [delta, fourierErrorScale]
    positivity
  have hgramPsd := Matrix.PosSemidef.conjTranspose_mul_mul_same
    (WitnessGeometry.ComparisonGramRank.gram_psd X) (modes ι)
  have hA : ComplexPosSemidef A := by
    refine ⟨hgramPsd.1, ?_⟩
    intro z
    have hz := hgramPsd.dotProduct_mulVec_nonneg z
    exact (Complex.nonneg_iff.mp hz).1
  have hdiag : B = Matrix.diagonal (fun p =>
      WitnessGeometry.ComparisonGramRank.spectrum c
        (WitnessGeometry.SpectralSupportRank.sample p)) := by
    dsimp [B, c]
    exact comparisonMatrix_mode_compression_diagonal _
  have happrox : ∀ z : Point ι → ℂ,
      abs (((star z) ⬝ᵥ (A *ᵥ z)).re -
          ∑ p, lambda p * Complex.normSq (z p)) ≤
        delta * (∑ p, Complex.normSq (z p)) := by
    intro z
    have herr := gram_compression_canonical_error_of_pattern_variation
      X epsilon hepsilon hvariation z
    have hqsub : (star z) ⬝ᵥ ((A - B) *ᵥ z) =
        (star z) ⬝ᵥ (A *ᵥ z) - (star z) ⬝ᵥ (B *ᵥ z) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hBquad : ((star z) ⬝ᵥ (B *ᵥ z)).re =
        ∑ p, lambda p * Complex.normSq (z p) := by
      rw [hdiag]
      exact quadratic_form_diagonal_complex_re
        (fun p => WitnessGeometry.ComparisonGramRank.spectrum c
          (WitnessGeometry.SpectralSupportRank.sample p)) z
    have herr' :
        |((star z) ⬝ᵥ ((A - B) *ᵥ z)).re| ≤
          delta * (∑ p, Complex.normSq (z p)) := by
      simpa [A, B, modeCompression, delta, fourierErrorScale, c,
        Matrix.sub_mulVec, dotProduct_sub] using herr
    calc
      |((star z) ⬝ᵥ (A *ᵥ z)).re -
          ∑ p, lambda p * Complex.normSq (z p)| =
          |((star z) ⬝ᵥ (A *ᵥ z) - (star z) ⬝ᵥ (B *ᵥ z)).re| := by
            rw [Complex.sub_re, hBquad]
      _ = |((star z) ⬝ᵥ ((A - B) *ᵥ z)).re| := by rw [← hqsub]
      _ ≤ delta * (∑ p, Complex.normSq (z p)) := herr'
  have hnonneg : ∀ p : Point ι, 0 ≤ lambda p + delta := by
    intro p
    let e : Point ι → ℂ := Pi.single p 1
    have hpos := hA.2 e
    have heapprox := happrox e
    have hsingle : (star e) ⬝ᵥ (A *ᵥ e) = A p p := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hnorm : ∑ q : Point ι, Complex.normSq (e q) = 1 := by
      simp [e, Pi.single_apply]
    have hspec : ∑ q : Point ι, lambda q * Complex.normSq (e q) = lambda p := by
      simp [e, Pi.single_apply]
    rw [hsingle] at hpos
    rw [hnorm, hspec, hsingle] at heapprox
    have hupper := (abs_le.mp heapprox).2
    nlinarith
  have hmass : V ≤ ∑ p : Point ι, (lambda p + delta) := by
    calc
      V ≤ ∑ p : Point ι, (A p p).re := by simpa [A] using htrace
      _ ≤ ∑ p : Point ι, (lambda p + delta) := by
        apply Finset.sum_le_sum
        intro p hp
        let e : Point ι → ℂ := Pi.single p 1
        have heapprox := happrox e
        have hsingle : (star e) ⬝ᵥ (A *ᵥ e) = A p p := by
          simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
        have hnorm : ∑ q : Point ι, Complex.normSq (e q) = 1 := by
          simp [e, Pi.single_apply]
        have hspec : ∑ q : Point ι, lambda q * Complex.normSq (e q) = lambda p := by
          simp [e, Pi.single_apply]
        rw [hnorm, hspec, hsingle] at heapprox
        have hupper := (abs_le.mp heapprox).2
        nlinarith
  have hmid : Midpoint (ι := ι) (fun p => lambda p + delta) :=
    canonicalSpectrum_shift_midpoint X epsilon
  have heven : ∀ signs,
      lambda (corner (opposite signs)) + delta =
        lambda (corner signs) + delta := by
    intro signs
    have hsample (v : ι → Bool) :
        WitnessGeometry.SpectralSupportRank.sample (corner v) =
          WitnessGeometry.SpectralSupportRank.corner v := by
      funext i
      simp [corner, WitnessGeometry.SpectralSupportRank.sample,
        WitnessGeometry.SpectralSupportRank.frequency,
        WitnessGeometry.SpectralSupportRank.corner,
        WitnessGeometry.SpectralSupportRank.sign]
    change (WitnessGeometry.ComparisonGramRank.spectrum c
        (WitnessGeometry.SpectralSupportRank.sample (corner (opposite signs)))).re + delta =
      (WitnessGeometry.ComparisonGramRank.spectrum c
        (WitnessGeometry.SpectralSupportRank.sample (corner signs))).re + delta
    rw [hsample, hsample]
    exact congrArg (fun x : ℝ => x + delta)
      (WitnessGeometry.ComparisonGramRank.spectrum_re_even c signs)
  have hgap' : 2 * delta < V / (6 : ℝ) ^ Fintype.card ι := by
    dsimp [delta, fourierErrorScale]
    nlinarith [hgap]
  have hfinal := rank_ge_antipodal_support_of_global_quadratic_form_error
    A hA lambda delta V hdelta hV hmid hnonneg heven hmass hgap' happrox
  have hcompressionRank : A.rank ≤
      (WitnessGeometry.ComparisonGramRank.gram X).rank := by
    calc
      A.rank ≤ ((modes ι)ᴴ * WitnessGeometry.ComparisonGramRank.gram X).rank :=
        Matrix.rank_mul_le_left _ _
      _ ≤ (WitnessGeometry.ComparisonGramRank.gram X).rank :=
        Matrix.rank_mul_le_right _ _
  have hgramRank := WitnessGeometry.ComparisonGramRank.gram_rank X
  exact hfinal.trans (hcompressionRank.trans (by rw [hgramRank]))

end

end ComposableWitnessGeometry.RobustComparisonGrid
