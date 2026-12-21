import ComposableWitnessGeometry.RelaxedJointExistence

/-!
# Minimum dimensions for the relaxed joint contract

This file turns the code-point contract into a minimum-dimension interface.
The geometric domain is the closed unit ball, matching the paper contract.
The explicit positive-slack construction happens to land on the sphere.
-/

namespace ComposableWitnessGeometry.RelaxedJointDimension

noncomputable section

variable {X : Type*}

def RelaxedJointCode
    (multiply : X → X → X) (separation epsilon : ℝ) (d : ℕ) : Prop :=
  ∃ E : X → EuclideanSpace ℝ (Fin d),
    Function.Injective E ∧
      (∀ x, ‖E x‖ ≤ 1) ∧
      (∀ ⦃x y⦄, x ≠ y →
        separation ^ 2 ≤ dist (E x) (E y) ^ 2) ∧
      (∀ x x' y y',
        dist (E (multiply x y)) (E (multiply x' y')) ^ 2 ≤
          (1 + epsilon) ^ 2 *
            (dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2))

def relaxedJointDimension
    (multiply : X → X → X) (separation epsilon : ℝ) : ℕ :=
  sInf {d | RelaxedJointCode multiply separation epsilon d}

/-- Exact joint multiplication always has a finite code-point realization on
the closed unit ball when the requested separation is at most `sqrt 2`.
Distinct states are sent to the standard orthonormal basis. -/
theorem exists_exact_joint_code
    [Fintype X] [DecidableEq X]
    (multiply : X → X → X) (separation : ℝ)
    (hseparation : separation ^ 2 ≤ 2) :
    RelaxedJointCode multiply separation 0 (Fintype.card X) := by
  have hfinite := RelaxedJointMetric.exists_exact_one_hot_joint_realization
    multiply separation hseparation
  rcases hfinite with ⟨encode, hinj, hnorm, hsep, hcontract⟩
  exact ⟨encode, hinj, fun x => by simp [hnorm x], hsep, by simpa using hcontract⟩

/-- The exact one-hot code also witnesses every nonnegative relaxation. -/
theorem exists_relaxed_joint_code_of_nonnegative_epsilon
    [Fintype X] [DecidableEq X]
    (multiply : X → X → X) (separation epsilon : ℝ)
    (hseparation : separation ^ 2 ≤ 2) (hepsilon : 0 ≤ epsilon) :
    ∃ d, RelaxedJointCode multiply separation epsilon d := by
  refine ⟨Fintype.card X, ?_⟩
  rcases exists_exact_joint_code multiply separation hseparation with
    ⟨E, hinj, hnorm, hsep, hcontract⟩
  refine ⟨E, hinj, hnorm, hsep, ?_⟩
  intro x x' y y'
  have hfactor : (1 + (0 : ℝ)) ^ 2 ≤ (1 + epsilon) ^ 2 := by nlinarith
  have hsum : 0 ≤ dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2 := by positivity
  exact (hcontract x x' y y').trans (mul_le_mul_of_nonneg_right hfactor hsum)

theorem relaxedJointDimension_le_of_code
    (multiply : X → X → X) (separation epsilon : ℝ) {d : ℕ}
    (hcode : RelaxedJointCode multiply separation epsilon d) :
    relaxedJointDimension multiply separation epsilon ≤ d := by
  exact Nat.sInf_le hcode

theorem relaxedJointDimension_attained
    (multiply : X → X → X) (separation epsilon : ℝ)
    (hex : ∃ d, RelaxedJointCode multiply separation epsilon d) :
    RelaxedJointCode multiply separation epsilon
      (relaxedJointDimension multiply separation epsilon) := by
  exact Nat.sInf_mem hex

theorem relaxedJointCode_mono_epsilon
    (multiply : X → X → X) (separation epsilon₁ epsilon₂ : ℝ)
    (h₁ : 0 ≤ epsilon₁) (hle : epsilon₁ ≤ epsilon₂) {d : ℕ}
    (hcode : RelaxedJointCode multiply separation epsilon₁ d) :
    RelaxedJointCode multiply separation epsilon₂ d := by
  rcases hcode with ⟨E, hinj, hnorm, hseparation, hcontract⟩
  refine ⟨E, hinj, hnorm, hseparation, ?_⟩
  intro x x' y y'
  have hfactor : (1 + epsilon₁) ^ 2 ≤ (1 + epsilon₂) ^ 2 := by
    nlinarith
  have hsum : 0 ≤ dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2 := by
    positivity
  exact (hcontract x x' y y').trans
    (mul_le_mul_of_nonneg_right hfactor hsum)

theorem relaxedJointDimension_mono_epsilon
    (multiply : X → X → X) (separation epsilon₁ epsilon₂ : ℝ)
    (h₁ : 0 ≤ epsilon₁) (hle : epsilon₁ ≤ epsilon₂)
    (hex₁ : ∃ d, RelaxedJointCode multiply separation epsilon₁ d) :
    relaxedJointDimension multiply separation epsilon₂ ≤
      relaxedJointDimension multiply separation epsilon₁ := by
  have hattain := relaxedJointDimension_attained multiply separation epsilon₁ hex₁
  exact relaxedJointDimension_le_of_code multiply separation epsilon₂
    (relaxedJointCode_mono_epsilon multiply separation epsilon₁ epsilon₂ h₁ hle hattain)

end

end ComposableWitnessGeometry.RelaxedJointDimension

#print axioms ComposableWitnessGeometry.RelaxedJointDimension.relaxedJointDimension_mono_epsilon
