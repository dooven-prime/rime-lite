import Formalization.DistanceEnvelope
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper XXVI v2.0: spectral comparison for the distance envelope

The extremal comparison vector and the Collatz--Wielandt upper bound for a
finite nonnegative matrix. The general pair-chain lift remains a manuscript
argument once the comparison inequality `Q V ≤ λ V` is available.
-/

namespace Rime.Paper26

open scoped BigOperators
open Matrix

theorem distanceWeight_pos {k j : ℕ} {x : ℝ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hx : 0 < x) :
    0 < distanceWeight k j x := by
  have hfac : 0 < (k : ℝ) - 1 := by
    have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    linarith
  have hterm : 0 < (x⁻¹) ^ 1 := pow_pos (inv_pos.mpr hx) _
  have hsum : 0 < ∑ ℓ ∈ Finset.Icc 1 j, (x⁻¹) ^ ℓ := by
    refine Finset.sum_pos' (fun ℓ _ => pow_nonneg (inv_nonneg.mpr hx.le) _) ?_
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, by simpa using hterm⟩
  exact mul_pos hfac hsum

theorem distanceWeight_le_depth {k D j : ℕ} {x : ℝ} (hk : 2 ≤ k) (hj : j ≤ D)
    (hx : 0 < x) :
    distanceWeight k j x ≤ distanceWeight k D x := by
  have hfac : 0 ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 D := by
    intro t ht
    have := Finset.mem_Icc.mp ht
    exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hj⟩
  have hsum :
      ∑ ℓ ∈ Finset.Icc 1 j, (x⁻¹) ^ ℓ ≤ ∑ ℓ ∈ Finset.Icc 1 D, (x⁻¹) ^ ℓ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ℓ _ _ => pow_nonneg (inv_nonneg.mpr hx.le) _)
  exact mul_le_mul_of_nonneg_left hsum hfac

/-- Collatz--Wielandt upper bound: a positive strict super-eigenvector bounds
every real eigenvalue of a finite nonnegative matrix. -/
theorem eigenvalue_le_of_positive_vector {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (V : ι → ℝ) (lam μ : ℝ) (w : ι → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (hV : ∀ i, 0 < V i)
    (hQV : ∀ i, ∑ j, Q i j * V j ≤ lam * V i)
    (hw : ∃ i, w i ≠ 0)
    (heig : ∀ i, ∑ j, Q i j * w j = μ * w i) :
    |μ| ≤ lam := by
  classical
  let ratio : ι → ℝ := fun i => |w i| / V i
  obtain ⟨i0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) ratio
    (Finset.univ_nonempty_iff.mpr (by
      rcases hw with ⟨i, _⟩
      exact ⟨i⟩))
  have hratio_nonneg : ∀ i, 0 ≤ ratio i := fun i =>
    div_nonneg (abs_nonneg _) (hV i).le
  have hMpos : 0 < ratio i0 := by
    rcases hw with ⟨i, hi⟩
    have : 0 < ratio i := div_pos (abs_pos.mpr hi) (hV i)
    exact lt_of_lt_of_le this (hmax i (Finset.mem_univ _))
  have hbound : ∀ j, |w j| ≤ ratio i0 * V j := by
    intro j
    have := hmax j (Finset.mem_univ _)
    exact (div_le_iff₀ (hV j)).mp this
  have hrow :
      |μ| * |w i0| ≤ ratio i0 * ∑ j, Q i0 j * V j := by
    have habs :
        |μ * w i0| = |∑ j, Q i0 j * w j| := by rw [heig]
    have hsum :
        |∑ j, Q i0 j * w j| ≤ ∑ j, Q i0 j * |w j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum ?_
      intro j _
      rw [abs_mul, abs_of_nonneg (hQ i0 j)]
    have hcmp :
        ∑ j, Q i0 j * |w j| ≤ ∑ j, Q i0 j * (ratio i0 * V j) := by
      refine Finset.sum_le_sum ?_
      intro j _
      exact mul_le_mul_of_nonneg_left (hbound j) (hQ i0 j)
    have hmul : ∑ j, Q i0 j * (ratio i0 * V j) = ratio i0 * ∑ j, Q i0 j * V j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    calc
      |μ| * |w i0| = |μ * w i0| := by rw [abs_mul]
      _ = |∑ j, Q i0 j * w j| := habs
      _ ≤ ∑ j, Q i0 j * |w j| := hsum
      _ ≤ ∑ j, Q i0 j * (ratio i0 * V j) := hcmp
      _ = ratio i0 * ∑ j, Q i0 j * V j := hmul
  have hQV0 : ∑ j, Q i0 j * V j ≤ lam * V i0 := hQV i0
  have hfinal : |μ| * |w i0| ≤ lam * |w i0| := by
    have : ratio i0 * ∑ j, Q i0 j * V j ≤ ratio i0 * (lam * V i0) :=
      mul_le_mul_of_nonneg_left hQV0 (hratio_nonneg i0)
    have hw0 : |w i0| = ratio i0 * V i0 := by
      unfold ratio
      field_simp [(hV i0).ne']
    calc
      |μ| * |w i0| ≤ ratio i0 * ∑ j, Q i0 j * V j := hrow
      _ ≤ ratio i0 * (lam * V i0) := this
      _ = lam * |w i0| := by rw [hw0]; ring
  have hw0pos : 0 < |w i0| := by
    have : 0 < ratio i0 * V i0 := mul_pos hMpos (hV i0)
    have hw0 : |w i0| = ratio i0 * V i0 := by
      unfold ratio
      field_simp [(hV i0).ne']
    rwa [hw0]
  exact le_of_mul_le_mul_right hfinal hw0pos

theorem rareRunPoly_eq_distancePoly (n : ℕ) (x : ℝ) :
    x ^ (n - 1) - ∑ j ∈ Finset.range (n - 1), x ^ j =
      distancePoly 2 (n - 1) x := by
  simp [distancePoly]
  ring

end Rime.Paper26
