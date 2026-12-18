import RubikSpectralCert.MatrixCoefficientWalk

/-!
# Ordered eigenvalues of the right walk

The matrix of the uniform right walk is Hermitian when the generators are
inverse-closed. A real eigenvalue strictly below the constant eigenvalue
gives a lower bound on the second eigenvalue in decreasing order.
-/

namespace RubikSpectralCert

open Matrix

variable {G : Type*} [Group G]

/-- In the row indexed by `g`, a generator `s` contributes at column `g * s`. -/
noncomputable def rightRegularWalkMatrix (S : Finset G) : Matrix G G ℂ := by
  classical
  exact Matrix.of fun g h => if g⁻¹ * h ∈ S then (S.card : ℂ)⁻¹ else 0

theorem rightRegularWalkMatrix_isHermitian (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) : (rightRegularWalkMatrix S).IsHermitian := by
  classical
  ext g h
  have hmem : h⁻¹ * g ∈ S ↔ g⁻¹ * h ∈ S := by
    constructor <;> intro hx <;> simpa using hS _ hx
  by_cases hx : g⁻¹ * h ∈ S
  · simp [rightRegularWalkMatrix, hx, hmem.mpr hx]
  · simp [rightRegularWalkMatrix, hx, hmem.not.mpr hx]

variable [Fintype G]

theorem rightRegularWalkMatrix_mulVec (S : Finset G) (f : G → ℂ) :
    rightRegularWalkMatrix S *ᵥ f = rightRegularWalk S f := by
  classical
  funext g
  calc
    (rightRegularWalkMatrix S *ᵥ f) g =
        ∑ s : G, (rightRegularWalkMatrix S) g (g * s) * f (g * s) := by
          rw [Matrix.mulVec, dotProduct]
          exact (Equiv.sum_comp (Equiv.mulLeft g) (fun h => rightRegularWalkMatrix S g h * f h)).symm
    _ = rightRegularWalk S f g := by
      simp only [rightRegularWalkMatrix, Matrix.of_apply, inv_mul_cancel_left, ite_mul, zero_mul,
        ← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ S),
        rightRegularWalk, Finset.mul_sum]

private theorem eigenvalues₀_contains_of_rightWalk_eigenfunction [DecidableEq G]
    {S : Finset G} (hM : (rightRegularWalkMatrix S).IsHermitian)
    {lam : ℝ} {f : G → ℂ} (hf : f ≠ 0)
    (heq : ∀ g, rightRegularWalk S f g = (lam : ℂ) * f g) :
    ∃ i, hM.eigenvalues₀ i = lam := by
  have heig : Module.End.HasEigenvalue (rightRegularWalkMatrix S).toLin' (lam : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨?_, hf⟩)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, rightRegularWalkMatrix_mulVec]
    exact funext heq
  have hm := heig.mem_spectrum
  rw [Matrix.spectrum_toLin', hM.spectrum_eq_image_range] at hm
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hm
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm i, ?_⟩
  simpa [Matrix.IsHermitian.eigenvalues] using congrArg Complex.re hi

/-- A nonzero eigenfunction at a real value below `1` bounds the second
eigenvalue of the uniform inverse-closed walk from below. -/
theorem le_rightRegularWalk_secondEigenvalue [DecidableEq G] (S : Finset G)
    (hS : S.Nonempty) (hInv : ∀ s ∈ S, s⁻¹ ∈ S) (hcard : 1 < Fintype.card G)
    {lam : ℝ} (hlt : lam < 1) {f : G → ℂ} (hf : f ≠ 0)
    (heq : ∀ g, rightRegularWalk S f g = (lam : ℂ) * f g) :
    lam ≤ (rightRegularWalkMatrix_isHermitian S hInv).eigenvalues₀ ⟨1, hcard⟩ := by
  let hM := rightRegularWalkMatrix_isHermitian S hInv
  obtain ⟨i, hi⟩ := eigenvalues₀_contains_of_rightWalk_eigenfunction hM hf heq
  have hone : (fun _ : G => (1 : ℂ)) ≠ 0 := by
    intro h
    simpa using congrFun h (1 : G)
  have hScard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  obtain ⟨j, hj⟩ := eigenvalues₀_contains_of_rightWalk_eigenfunction hM (lam := 1) hone
    (by intro g; simp [rightRegularWalk, hScard])
  have hji : j < i := by
    by_contra! h
    have hle := hM.eigenvalues₀_antitone h
    rw [hi, hj] at hle
    exact (not_le_of_gt hlt) hle
  have hidx : (⟨1, hcard⟩ : Fin (Fintype.card G)) ≤ i := by
    change 1 ≤ i.val
    exact Nat.one_le_of_lt hji
  exact hi ▸ hM.eigenvalues₀_antitone hidx

end RubikSpectralCert
