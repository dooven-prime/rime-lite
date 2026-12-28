import Mathlib

/-!
# Matrix-coefficient transfer to a finite-group walk

This module isolates the bridge from an eigenvector of a finite
representation average to an eigenfunction of the corresponding right walk
on the group. It does not define the Rubik group or identify the repository's
generator table with a group action.
-/

namespace RubikSpectralCert

open scoped BigOperators

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The average of a representation over a finite generator set. -/
noncomputable def representationAverage (ρ : G →* Module.End ℂ V) (S : Finset G) :
    Module.End ℂ V :=
  (S.card : ℂ)⁻¹ • ∑ s ∈ S, ρ s

/-- The right walk on scalar functions on the group. -/
noncomputable def rightRegularWalk (S : Finset G) (f : G → ℂ) (g : G) : ℂ :=
  (S.card : ℂ)⁻¹ * ∑ s ∈ S, f (g * s)

/-- A matrix coefficient of a representation. -/
noncomputable def representationMatrixCoefficient (ρ : G →* Module.End ℂ V)
    (φ : V →ₗ[ℂ] ℂ) (v : V) (g : G) : ℂ :=
  φ (ρ g v)

theorem representationMatrixCoefficient_rightWalk
    (ρ : G →* Module.End ℂ V) (S : Finset G) (φ : V →ₗ[ℂ] ℂ)
    (v : V) (lam : ℂ) (havg : representationAverage ρ S v = lam • v) (g : G) :
    rightRegularWalk S (representationMatrixCoefficient ρ φ v) g =
      lam * representationMatrixCoefficient ρ φ v g := by
  unfold rightRegularWalk representationMatrixCoefficient representationAverage at *
  rw [← map_sum]
  simp only [map_mul, Module.End.mul_apply]
  have htransport :
      (∑ x ∈ S, (ρ g) ((ρ x) v)) = (ρ g) ((∑ x ∈ S, ρ x) v) := by
    exact (map_sum (ρ g) (fun x => (ρ x) v) S).symm.trans
      (congrArg (ρ g) (map_sum (LinearMap.applyₗ v) ρ S).symm)
  rw [htransport]
  have havg' : (S.card : ℂ)⁻¹ • ((∑ x ∈ S, ρ x) v) = lam • v := by
    change (S.card : ℂ)⁻¹ • ((∑ x ∈ S, ρ x) v) = lam • v at havg
    exact havg
  calc
    (S.card : ℂ)⁻¹ * φ ((ρ g) ((∑ x ∈ S, ρ x) v)) =
        φ ((S.card : ℂ)⁻¹ • (ρ g) ((∑ x ∈ S, ρ x) v)) := by
          rw [← smul_eq_mul]
          exact (φ.map_smul _ _).symm
    _ = φ ((ρ g) ((S.card : ℂ)⁻¹ • ((∑ x ∈ S, ρ x) v))) := by
          congr 1
          exact (map_smul (ρ g) _ _).symm
    _ = φ ((ρ g) (lam • v)) := by rw [havg']
    _ = lam * φ ((ρ g) v) := by simp [map_smul, smul_eq_mul]

theorem representationMatrixCoefficient_one
    (ρ : G →* Module.End ℂ V) (φ : V →ₗ[ℂ] ℂ) (v : V) :
    representationMatrixCoefficient ρ φ v 1 = φ v := by
  simp [representationMatrixCoefficient]

theorem representationMatrixCoefficient_ne_zero
    (ρ : G →* Module.End ℂ V) (φ : V →ₗ[ℂ] ℂ) (v : V)
    (hv : φ v ≠ 0) :
    representationMatrixCoefficient ρ φ v ≠ 0 := by
  intro hzero
  apply hv
  rw [← representationMatrixCoefficient_one ρ φ v]
  exact congrFun hzero 1

theorem exists_linearFunctional_ne_zero_on_vector
    [FiniteDimensional ℂ V] (v : V) (hv : v ≠ 0) :
    ∃ φ : V →ₗ[ℂ] ℂ, φ v ≠ 0 := by
  let b := Module.finBasis ℂ V
  have hb : b.repr v ≠ 0 := by
    intro hzero
    apply hv
    exact b.repr.injective (by simpa using hzero)
  classical
  have hcoord : ∃ i, (b.repr v) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hb
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hcoord
  exact ⟨b.coord i, hi⟩

theorem exists_nonzero_rightWalk_eigenfunction_of_representation_eigenvector
    [FiniteDimensional ℂ V] (ρ : G →* Module.End ℂ V) (S : Finset G)
    (v : V) (lam : ℂ) (hv : v ≠ 0)
    (havg : representationAverage ρ S v = lam • v) :
    ∃ f : G → ℂ, f ≠ 0 ∧ ∀ g,
      rightRegularWalk S f g = lam * f g := by
  obtain ⟨φ, hφ⟩ := exists_linearFunctional_ne_zero_on_vector v hv
  let f := representationMatrixCoefficient ρ φ v
  refine ⟨f, representationMatrixCoefficient_ne_zero ρ φ v hφ, ?_⟩
  intro g
  exact representationMatrixCoefficient_rightWalk ρ S φ v lam havg g

end RubikSpectralCert
