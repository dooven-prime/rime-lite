import ComposableWitnessGeometry.RelaxedJointMetric
import WitnessGeometry.NearOrthogonalCode

/-!
# Positive-slack realizations of finite binary algebras

The XLIX finite-potential construction supplies nonnegative near-orthogonal
codes from a bit-budget bound.  Combined with the one-sided distance estimate,
it gives an exact algebraic realization whose metric multiplication contract
has the requested positive slack.
-/

namespace ComposableWitnessGeometry.RelaxedJointExistence

open ComposableWitnessGeometry.RelaxedJointMetric
open WitnessGeometry.NearOrthogonalCode

/-- The XLIX code dimension for the sharper nonnegative-correlation budget. -/
noncomputable def positiveSlackDimension (B : ℕ) (separation epsilon : ℝ) : ℕ :=
  columnCount B (positiveSlackDelta separation epsilon) + 1

/-- Any finite deterministic binary operation has an exact code-point
realization with positive joint metric slack.  The code dimension is explicit
once a bit budget for the state set is supplied.  No associativity or unit is
assumed for the binary operation. -/
theorem exists_relaxed_finite_algebra_code
    {X : Type*} [Fintype X]
    (multiply : X → X → X)
    (B : ℕ) (hcard : Fintype.card X ≤ 2 ^ B)
    (separation epsilon : ℝ)
    (hsep : 0 < separation) (hsep_sq : separation ^ 2 < 2)
    (heps : 0 < epsilon) :
    ∃ V : X → EuclideanSpace ℝ
        (Fin (positiveSlackDimension B separation epsilon)),
      Function.Injective V ∧
      (∀ x, ‖V x‖ ^ 2 = 1) ∧
      (∀ ⦃x y⦄, x ≠ y →
        separation ^ 2 ≤ dist (V x) (V y) ^ 2) ∧
      (∀ x x' y y',
        dist (V (multiply x y)) (V (multiply x' y')) ^ 2 ≤
          (1 + epsilon) ^ 2 *
            (dist (V x) (V x') ^ 2 + dist (V y) (V y') ^ 2)) ∧
      Module.finrank ℝ
          (EuclideanSpace ℝ (Fin (positiveSlackDimension B separation epsilon))) =
        positiveSlackDimension B separation epsilon := by
  let delta := positiveSlackDelta separation epsilon
  have hdelta := positiveSlackDelta_spec separation epsilon hsep hsep_sq heps
  obtain ⟨V, hV⟩ := exists_near_orthogonal_label_code_of_card_le
    B hcard delta hdelta.1 hdelta.2.1
  have hcontract := positive_slack_code_contract multiply V separation epsilon
    hsep hsep_sq heps hV.unit_norm_sq
    (fun {x y} hxy => hV.inner_nonneg hxy)
    (fun {x y} hxy => hV.inner_le hxy)
  refine ⟨V, ?_, hV.unit_norm_sq, hcontract.1, hcontract.2, ?_⟩
  · intro x y hxy
    by_contra hne
    have hdist := hcontract.1 hne
    rw [hxy, dist_self] at hdist
    have hpositive : 0 < separation ^ 2 := sq_pos_of_pos hsep
    nlinarith
  · exact finrank_euclideanSpace_fin

end ComposableWitnessGeometry.RelaxedJointExistence

#print axioms ComposableWitnessGeometry.RelaxedJointExistence.exists_relaxed_finite_algebra_code
