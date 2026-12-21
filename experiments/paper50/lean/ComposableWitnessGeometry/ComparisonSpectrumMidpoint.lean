import WitnessGeometry.ComparisonGramRank
import ComposableWitnessGeometry.QuantitativeAntipodalSupport

/-!
# Midpoint identities for interpolated comparison spectra

The midpoint condition belongs to the comparison spectrum, independently of
positive semidefiniteness or any actual history model.
-/

namespace ComposableWitnessGeometry.ComparisonSpectrumMidpoint

open WitnessGeometry.SpectralSupportRank
open ComposableWitnessGeometry.QuantitativeAntipodalSupport
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weight_sample_midpoint (v : ι → Bool) (p : Point ι)
    (i : ι) (hpi : p i = none) :
    2 * weight v (sample p) =
      weight v (sample (Function.update p i (some false))) +
        weight v (sample (Function.update p i (some true))) := by
  classical
  let R : ℝ := ∏ j ∈ (Finset.univ : Finset ι).erase i,
    (1 + WitnessGeometry.SpectralSupportRank.corner v j * sample p j) / 2
  have hfactor (b : Option Bool) :
      weight v (sample (Function.update p i b)) =
        R * ((1 + WitnessGeometry.SpectralSupportRank.corner v i * frequency b) / 2) := by
    unfold weight
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [sample, (Finset.mem_erase.mp hj).1]
    · simp [sample]
  have hup : Function.update p i none = p := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [hpi]
    · simp [Function.update, hji]
  have h0 : weight v (sample p) =
      R * ((1 + WitnessGeometry.SpectralSupportRank.corner v i * frequency none) / 2) := by
    simpa [hup] using hfactor none
  rw [h0, hfactor (some false), hfactor (some true)]
  simp [frequency, WitnessGeometry.SpectralSupportRank.sign]
  ring

/-- Every function expressed by the frozen multilinear interpolation weights
satisfies the local midpoint rule on the three-point grid. -/
theorem midpoint_of_interpolate (f : (ι → ℝ) → ℝ) :
    Midpoint (fun p : Point ι => interpolate f (sample p)) := by
  intro p i hpi
  let value (q : Point ι) : ℝ := Finset.univ.sum (fun v : ι → Bool =>
    f (corner v) * weight v (sample q))
  change value p = (value (Function.update p i (some false)) +
    value (Function.update p i (some true))) / 2
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
  dsimp [value]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have h := weight_sample_midpoint v p i hpi
  calc
    _ = f (corner v) * (2 * weight v (sample p)) := by ring
    _ = f (corner v) * (weight v (sample (Function.update p i (some false))) +
          weight v (sample (Function.update p i (some true)))) := by rw [h]
    _ = _ := by ring

omit [Fintype ι] in
/-- Adding a constant preserves the midpoint identity. -/
theorem midpoint_add_const (f : Point ι → ℝ) (hmid : Midpoint f) (a : ℝ) :
    Midpoint (fun p => f p + a) := by
  intro p i hpi
  have h := hmid p i hpi
  dsimp
  linarith

theorem spectrum_re_sample_midpoint (c : (ι → Ordering) → ℝ) :
    Midpoint (fun p : Point ι =>
      (WitnessGeometry.ComparisonGramRank.spectrum c (sample p)).re) := by
  have h := midpoint_of_interpolate
    (fun z => (WitnessGeometry.ComparisonGramRank.spectrum c z).re)
  simpa only [← WitnessGeometry.ComparisonGramRank.spectrum_re_interpolate] using h

end

end ComposableWitnessGeometry.ComparisonSpectrumMidpoint

#print axioms
  ComposableWitnessGeometry.ComparisonSpectrumMidpoint.spectrum_re_sample_midpoint
