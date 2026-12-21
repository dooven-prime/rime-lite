import ComposableWitnessGeometry.RelaxedJointDimension
import WitnessGeometry.NearCriticalSphere

/-! A signed orthonormal basis attains the critical static packing bound
for any finite binary operation once its joint Lipschitz factor is sqrt 2. -/

namespace ComposableWitnessGeometry.CriticalOrthoplex

open scoped BigOperators
open ComposableWitnessGeometry.RelaxedJointDimension

noncomputable section

def orthoplexCode {N : ℕ} (x : Fin N) : EuclideanSpace ℝ (Fin ((N + 1) / 2)) :=
  EuclideanSpace.single ⟨x.val / 2, by omega⟩ (if x.val % 2 = 0 then 1 else -1)

theorem orthoplexCode_norm {N : ℕ} (x : Fin N) : ‖orthoplexCode x‖ = 1 := by
  unfold orthoplexCode
  split_ifs <;> simp

theorem orthoplexCode_distance_band {N : ℕ} {x y : Fin N} (hxy : x ≠ y) :
    2 ≤ dist (orthoplexCode x) (orthoplexCode y) ^ 2 ∧
      dist (orthoplexCode x) (orthoplexCode y) ^ 2 ≤ 4 := by
  have hvalues : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rw [dist_eq_norm, norm_sub_sq_real, orthoplexCode_norm, orthoplexCode_norm]
  by_cases hindex : x.val / 2 = y.val / 2
  · have hparity : (x.val % 2 = 0) ↔ ¬(y.val % 2 = 0) := by omega
    have hinner : inner ℝ (orthoplexCode x) (orthoplexCode y) = -1 := by
      unfold orthoplexCode
      rw [EuclideanSpace.inner_single_left]
      by_cases hx : x.val % 2 = 0
      · have hy : y.val % 2 ≠ 0 := hparity.mp hx
        simp [hx, hy, hindex]
      · have hy : y.val % 2 = 0 := by omega
        simp [hx, hy, hindex]
    rw [hinner]
    norm_num
  · have hinner : inner ℝ (orthoplexCode x) (orthoplexCode y) = 0 := by
      unfold orthoplexCode
      rw [EuclideanSpace.inner_single_left]
      simp [hindex]
    rw [hinner]
    norm_num

theorem exists_critical_joint_code
    {X : Type*} [Fintype X] [DecidableEq X]
    (multiply : X → X → X) (epsilon : ℝ) (hepsilon : Real.sqrt 2 - 1 ≤ epsilon) :
    RelaxedJointCode multiply (Real.sqrt 2) epsilon ((Fintype.card X + 1) / 2) := by
  let E : X → EuclideanSpace ℝ (Fin ((Fintype.card X + 1) / 2)) :=
    fun x => orthoplexCode (Fintype.equivFin X x)
  have hband : ∀ ⦃x y : X⦄, x ≠ y →
      2 ≤ dist (E x) (E y) ^ 2 ∧ dist (E x) (E y) ^ 2 ≤ 4 := by
    intro x y hxy
    exact orthoplexCode_distance_band (fun h => hxy ((Fintype.equivFin X).injective h))
  have hinj : Function.Injective E := by
    intro x y heq
    by_contra hxy
    have h := (hband hxy).1
    rw [heq, dist_self] at h
    norm_num at h
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfactor : 4 ≤ (1 + epsilon) ^ 2 * 2 := by
    have hle : Real.sqrt 2 ≤ 1 + epsilon := by linarith
    have hsquared := mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg (Real.sqrt_nonneg 2) (hle.trans' (Real.sqrt_nonneg 2)))
    nlinarith
  refine ⟨E, hinj, fun x => (orthoplexCode_norm _).le, ?_, ?_⟩
  · intro x y hxy
    rw [hsqrt]
    exact (hband hxy).1
  · exact RelaxedJointMetric.joint_sq_lipschitz_of_relative_distance_band
      multiply E 2 4 (1 + epsilon) hband hfactor

theorem relaxedJointDimension_critical_eq
    {X : Type*} [Fintype X] [DecidableEq X]
    (multiply : X → X → X) (hcard : 2 ≤ Fintype.card X)
    (epsilon : ℝ) (hepsilon : Real.sqrt 2 - 1 ≤ epsilon) :
    relaxedJointDimension multiply (Real.sqrt 2) epsilon = (Fintype.card X + 1) / 2 := by
  classical
  have hcode := exists_critical_joint_code multiply epsilon hepsilon
  have hupper := relaxedJointDimension_le_of_code multiply (Real.sqrt 2) epsilon hcode
  obtain ⟨E, _, hb, hg, _⟩ := relaxedJointDimension_attained
    multiply (Real.sqrt 2) epsilon ⟨_, hcode⟩
  let d := relaxedJointDimension multiply (Real.sqrt 2) epsilon
  let A : Matrix X (Fin d) ℝ := fun x j => (E x).ofLp j
  have hunit (x : X) : ∑ j, (A x j) ^ 2 ≤ 1 := by
    change ∑ j, ((E x).ofLp j) ^ 2 ≤ 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    simpa using pow_le_pow_left₀ (norm_nonneg (E x)) (hb x) 2
  have hgap (x y : X) (hxy : x ≠ y) : 2 ≤ ∑ j, (A x j - A y j) ^ 2 := by
    have h := hg hxy
    rw [Real.sq_sqrt (by norm_num), dist_eq_norm, EuclideanSpace.real_norm_sq_eq] at h
    exact h
  have hlower := WitnessGeometry.NearCriticalSphere.finite_family_dimension_lower_bound_at_orthogonality
    A hcard hunit hgap
  simp only [Fintype.card_fin] at hlower
  exact le_antisymm hupper hlower

end

end ComposableWitnessGeometry.CriticalOrthoplex

#print axioms ComposableWitnessGeometry.CriticalOrthoplex.exists_critical_joint_code
#print axioms ComposableWitnessGeometry.CriticalOrthoplex.relaxedJointDimension_critical_eq
