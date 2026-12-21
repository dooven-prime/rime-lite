import ActualGrid.ActualRelaxedExistence
import ComposableWitnessGeometry.RelaxedJointDimension

/-!
# Minimum relaxed dimensions for the frozen XLVIII summary carrier

This is the model adapter for `RelaxedJointDimension`.  It records the
minimum dimension of an exact code-point realization of the chronological
summary product and exposes the explicit finite-potential construction as an
upper bound.
-/

namespace ComposableWitnessGeometry.ActualRelaxedDimension

open ComposableWitnessGeometry.ActualRelaxedExistence
open ComposableWitnessGeometry.ActualFactorialContexts
open ComposableWitnessGeometry.RelaxedJointDimension
open HistoryContextAlgebra

noncomputable section

variable {n : ℕ} [NeZero n]

def actualRelaxedJointDimension
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (separation epsilon : ℝ) : ℕ :=
  relaxedJointDimension (actualMul F hn) separation epsilon

/-- Feasibility includes zero slack, witnessed by the exact full-state
one-hot construction. -/
theorem actualRelaxedJointCode_nonempty
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation epsilon : ℝ) (hsep_sq : separation ^ 2 ≤ 2)
    (heps : 0 ≤ epsilon) :
    ∃ d, RelaxedJointCode (actualMul F hn) separation epsilon d := by
  obtain ⟨E, hinj, hnorm, hseparation, hcontract⟩ :=
    exists_actual_exact_joint_code F hn separation hsep_sq
  have hcode : RelaxedJointCode (actualMul F hn) separation 0 (actualSummaryCard F) :=
    ⟨E, hinj, hnorm, hseparation, by simpa using hcontract⟩
  exact ⟨actualSummaryCard F,
    relaxedJointCode_mono_epsilon (actualMul F hn) separation 0 epsilon
      (by norm_num) heps hcode⟩

/-- The actual closed-ball minimum is attained for all nonnegative slack,
including the exact contract and critical separation. -/
theorem actualRelaxedJointDimension_attained
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation epsilon : ℝ) (hsep_sq : separation ^ 2 ≤ 2)
    (heps : 0 ≤ epsilon) :
    RelaxedJointCode (actualMul F hn) separation epsilon
      (actualRelaxedJointDimension F hn separation epsilon) := by
  change RelaxedJointCode (actualMul F hn) separation epsilon
    (relaxedJointDimension (actualMul F hn) separation epsilon)
  exact relaxedJointDimension_attained _ _ _
    (actualRelaxedJointCode_nonempty F hn separation epsilon hsep_sq heps)

theorem actualRelaxedJointDimension_le_constructed
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation epsilon : ℝ) (hsep : 0 < separation)
    (hsep_sq : separation ^ 2 < 2) (heps : 0 < epsilon) :
    actualRelaxedJointDimension F hn separation epsilon ≤
      actualPositiveSlackDimension n separation epsilon := by
  change relaxedJointDimension (actualMul F hn) separation epsilon ≤
    actualPositiveSlackDimension n separation epsilon
  apply relaxedJointDimension_le_of_code
  obtain ⟨E, hinj, hnorm_sq, hnorm, hsep_code, hcontract⟩ :=
    exists_actual_relaxed_joint_code F hn separation epsilon hsep hsep_sq heps
  exact ⟨E, hinj, fun x => (hnorm x).le, hsep_code, hcontract⟩

theorem actualRelaxedJointDimension_mono_epsilon
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation epsilon₁ epsilon₂ : ℝ)
    (hsep_sq : separation ^ 2 ≤ 2)
    (hε₁ : 0 ≤ epsilon₁) (hle : epsilon₁ ≤ epsilon₂) :
    actualRelaxedJointDimension F hn separation epsilon₂ ≤
      actualRelaxedJointDimension F hn separation epsilon₁ := by
  exact relaxedJointDimension_mono_epsilon (actualMul F hn) separation
    epsilon₁ epsilon₂ hε₁ hle
      (actualRelaxedJointCode_nonempty F hn separation epsilon₁ hsep_sq hε₁)

theorem actualRelaxedJointDimension_le_exact_one_hot
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (separation : ℝ) (hsep_sq : separation ^ 2 ≤ 2) :
    actualRelaxedJointDimension F hn separation 0 ≤ actualSummaryCard F := by
  obtain ⟨E, hinj, hnorm, hseparation, hcontract⟩ :=
    exists_actual_exact_joint_code F hn separation hsep_sq
  apply relaxedJointDimension_le_of_code
  exact ⟨E, hinj, hnorm, hseparation, by simpa using hcontract⟩

end

end ComposableWitnessGeometry.ActualRelaxedDimension

#print axioms
  ComposableWitnessGeometry.ActualRelaxedDimension.actualRelaxedJointDimension_le_constructed
