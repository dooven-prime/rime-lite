import Mathlib

/-!
# Abstract singular-relaxation interfaces

This file records the order-theoretic part of the retention-ratio argument.
The concrete minimum dimensions and their compactness/asymptotic estimates are
model-specific inputs and are deliberately not defined here.
-/

namespace ComposableWitnessGeometry.SingularRelaxation

open Filter Set
open scoped Topology

noncomputable section

/-- The dimension retained by a relaxed contract, normalized by the exact
dimension. The denominator is required to be positive whenever this ratio is
used. -/
def retentionRatio (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ) (epsilon : ℝ) : ℝ :=
  relaxed n epsilon / exact n

theorem retentionRatio_eq_one_of_eq
    (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ)
    (hexact : exact n ≠ 0)
    {epsilon : ℝ} (heq : relaxed n epsilon = exact n) :
    retentionRatio exact relaxed n epsilon = 1 := by
  simp [retentionRatio, heq, hexact]

theorem retentionRatio_nonneg
    (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ) (epsilon : ℝ)
    (hexact : 0 < exact n) (hrelaxed : 0 ≤ relaxed n epsilon) :
    0 ≤ retentionRatio exact relaxed n epsilon := by
  exact div_nonneg hrelaxed (le_of_lt hexact)

theorem retentionRatio_pos
    (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ) (epsilon : ℝ)
    (hexact : 0 < exact n) (hrelaxed : 0 < relaxed n epsilon) :
    0 < retentionRatio exact relaxed n epsilon := by
  exact div_pos hrelaxed hexact

theorem retentionRatio_le_one
    (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ) (epsilon : ℝ)
    (hexact : 0 < exact n) (hrelaxed : relaxed n epsilon ≤ exact n) :
    retentionRatio exact relaxed n epsilon ≤ 1 := by
  unfold retentionRatio
  exact (div_le_iff₀ hexact).2 (by simpa using hrelaxed)

/-- A positive fixed-size plateau implies that the retention ratio tends to one
along positive slack approaching zero. This is the compactness conclusion in
an abstract form. -/
theorem tendsto_retentionRatio_one_of_plateau
    (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ)
    (hexact : exact n ≠ 0) (delta : ℝ) (hdelta : 0 < delta)
    (hplateau : ∀ {epsilon : ℝ}, 0 < epsilon → epsilon < delta →
      relaxed n epsilon = exact n) :
    Tendsto (fun epsilon : ℝ => retentionRatio exact relaxed n epsilon)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by
  refine (tendsto_congr' ?_).2 tendsto_const_nhds
  have hlt : Iio delta ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
    change Iio delta ∈ nhds 0 ⊓ Filter.principal (Ioi 0)
    exact Filter.mem_inf_of_inter (Iio_mem_nhds hdelta)
      (show Ioi 0 ∈ Filter.principal (Ioi 0) from Set.Subset.rfl)
      (by intro x hx; exact hx.1)
  filter_upwards [self_mem_nhdsWithin, hlt] with epsilon hepsilon hlt
  exact retentionRatio_eq_one_of_eq exact relaxed n hexact
    (hplateau hepsilon hlt)

/-- A pointwise upper bound on the relaxed dimension and a positive lower bound
on the exact dimension immediately give a retention-ratio bound. -/
theorem retentionRatio_le_of_bounds
    (exact : ℕ → ℝ) (relaxed : ℕ → ℝ → ℝ) (n : ℕ) (epsilon : ℝ)
    {upper lower : ℝ}
    (hexact : 0 < exact n) (hrelaxed : 0 ≤ relaxed n epsilon)
    (hupper : relaxed n epsilon ≤ upper)
    (hlower : lower ≤ exact n) (hlower_pos : 0 < lower) :
    retentionRatio exact relaxed n epsilon ≤ upper / lower := by
  unfold retentionRatio
  have hdiv : relaxed n epsilon / exact n ≤ upper / exact n := by
    exact div_le_div_of_nonneg_right hupper (le_of_lt hexact)
  have hupper_nonneg : 0 ≤ upper := le_trans hrelaxed hupper
  exact hdiv.trans (div_le_div_of_nonneg_left hupper_nonneg hlower_pos hlower)

/-- If a nonnegative retention ratio is eventually bounded above by a sequence
tending to zero, then the ratio also tends to zero. The model-specific work is
to prove the upper sequence tends to zero. -/
theorem tendsto_zero_of_nonneg_le_tendsto_zero
    (ratio upper : ℕ → ℝ)
    (hratio : ∀ n, 0 ≤ ratio n)
    (hupper : Tendsto upper atTop (nhds 0))
    (hbound : ∀ᶠ n in atTop, ratio n ≤ upper n) :
    Tendsto ratio atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    hupper ?_ hbound
  exact Eventually.of_forall hratio

end

end ComposableWitnessGeometry.SingularRelaxation

#print axioms ComposableWitnessGeometry.SingularRelaxation.tendsto_retentionRatio_one_of_plateau
#print axioms ComposableWitnessGeometry.SingularRelaxation.retentionRatio_nonneg
#print axioms ComposableWitnessGeometry.SingularRelaxation.retentionRatio_pos
#print axioms ComposableWitnessGeometry.SingularRelaxation.retentionRatio_le_one
#print axioms ComposableWitnessGeometry.SingularRelaxation.retentionRatio_le_of_bounds
#print axioms ComposableWitnessGeometry.SingularRelaxation.tendsto_zero_of_nonneg_le_tendsto_zero
