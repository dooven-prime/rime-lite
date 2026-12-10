import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! The disjoint-ball packing inequality, independent of the grid proof. -/

namespace WitnessGeometry.FiniteEuclideanPacking

open MeasureTheory Metric Set Module
open scoped ENNReal Function

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The usual volume packing inequality holds in any finite-dimensional real
normed space. The finite set is contained in the closed unit ball. -/
theorem card_le_of_separated (A : Finset V) {s : ℝ} (hs : 0 < s)
    (hball : ∀ u ∈ A, ‖u‖ ≤ 1)
    (hgap : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → s ≤ dist u v) :
    (A.card : ℝ) ≤ (1 + 2 / s) ^ finrank ℝ V := by
  borelize V
  let μ : Measure V := Measure.addHaar
  let δ : ℝ := s / 2
  let ρ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hρ : 0 < ρ := by positivity
  have hdisj : (A : Set V).Pairwise (Disjoint on fun x => ball x δ) := by
    intro u hu v hv huv
    apply ball_disjoint_ball
    have hh := hgap u hu v hv huv
    dsimp [δ]
    linarith
  have hsub : (⋃ u ∈ A, ball u δ) ⊆ ball (0 : V) ρ := by
    refine iUnion₂_subset fun u hu => ball_subset_ball' ?_
    rw [dist_zero_right]
    have := hball u hu
    dsimp [ρ]
    linarith
  have hmul :
      (A.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ V) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ finrank ℝ V) * μ (ball 0 1) := by
    calc
      _ = μ (⋃ u ∈ A, ball u δ) := by
        rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : V) ρ) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hm :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : V) zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hmul
  have hh : (A.card : ℝ) * δ ^ finrank ℝ V ≤ ρ ^ finrank ℝ V := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hm
  calc
    _ ≤ ρ ^ finrank ℝ V / δ ^ finrank ℝ V := (le_div_iff₀ (pow_pos hδ _)).mpr hh
    _ = _ := by
      rw [← div_pow]
      congr 1
      dsimp [ρ, δ]
      field_simp
      ring

theorem ceil_log_card_le_of_separated (A : Finset V) (hA : A.Nonempty) {s : ℝ}
    (hs : 0 < s) (hball : ∀ u ∈ A, ‖u‖ ≤ 1)
    (hgap : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → s ≤ dist u v) :
    ⌈Real.log A.card / Real.log (1 + 2 / s)⌉₊ ≤ finrank ℝ V := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : 1 < 1 + 2 / s := by
    have h : 0 < (2 : ℝ) / s := by positivity
    linarith
  have h := Real.log_le_log hn (card_le_of_separated A hs hball hgap)
  rw [Real.log_pow] at h
  exact Nat.ceil_le.mpr ((div_le_iff₀ (Real.log_pos hb)).mpr (by simpa [mul_comm] using h))

/-- Indexed form: a positive gap makes the map injective, so no cardinality
is lost in passing to the finite set of centers. -/
theorem ceil_log_card_le_of_family {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → V) {s : ℝ} (hs : 0 < s) (hball : ∀ i, ‖a i‖ ≤ 1)
    (hgap : ∀ i j, i ≠ j → s ≤ dist (a i) (a j)) :
    ⌈Real.log (Fintype.card ι) / Real.log (1 + 2 / s)⌉₊ ≤ finrank ℝ V := by
  classical
  have hinj : Function.Injective a := by
    intro i j h
    by_contra hij
    have hh := hgap i j hij
    rw [h, dist_self] at hh
    exact hs.not_ge hh
  let A := Finset.univ.image a
  have hc : A.card = Fintype.card ι := by simp [A, Finset.card_image_of_injective _ hinj]
  rw [← hc]
  apply ceil_log_card_le_of_separated A (Finset.card_pos.mp (hc ▸ Fintype.card_pos)) hs
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hball i
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hgap i j (fun h => huv (congrArg a h))

end WitnessGeometry.FiniteEuclideanPacking
