import ActualGrid.ActualRelaxedRankBound
import ComposableWitnessGeometry.RelaxationPlateau
import ComposableWitnessGeometry.SingularRelaxation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two iterated limits on the actual quotient. A polynomial majorant
at fixed positive slack suffices; the uniform scale theorem is not needed. -/

namespace ComposableWitnessGeometry.ActualSingularRelaxation

open Filter Set HistoryContextAlgebra
open ComposableWitnessGeometry.ActualRelaxedDimension
open ComposableWitnessGeometry.ActualRelaxedRankBound
open ComposableWitnessGeometry.ActualRelaxedExistence
open ComposableWitnessGeometry.RelaxedJointDimension
open ComposableWitnessGeometry.RelaxationPlateau
open ComposableWitnessGeometry.SingularRelaxation
open scoped Topology

noncomputable section

theorem actualRelaxedJointDimension_plateau {n : ℕ} [NeZero n]
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) :
    ∃ delta > (0 : ℝ), ∀ epsilon : ℝ, 0 ≤ epsilon → epsilon < delta →
      actualRelaxedJointDimension F hn s epsilon = actualRelaxedJointDimension F hn s 0 :=
  relaxedJointDimension_plateau _ s hs
    (actualRelaxedJointCode_nonempty F hn s 0 hsq le_rfl)

/-- Indexing by `n + 8` omits only the finite prefix before a rank-two grid fits.
Seeds may be chosen separately at each size. -/
abbrev SeedFamily := ∀ n : ℕ, Finset (ZMod (n + 8))

def actualDimensionFamily (F : SeedFamily) (s : ℝ) (n : ℕ) (epsilon : ℝ) : ℝ :=
  actualRelaxedJointDimension (F n) (by omega) s epsilon

def actualRetention (F : SeedFamily) (s : ℝ) (n : ℕ) (epsilon : ℝ) : ℝ :=
  retentionRatio (fun n => actualDimensionFamily F s n 0) (actualDimensionFamily F s) n epsilon

theorem exact_dimension_exponential_lower_bound (F : SeedFamily)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (n : ℕ) :
    Real.exp ((3 * s ^ 2 * Real.log 2 / 64) * n) ≤ actualDimensionFamily F s n 0 := by
  let r := (n + 8) / 4
  let t := ⌈(3 * s ^ 2 / 8) * (r : ℝ) / 2⌉₊
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hroom : 4 * r ≤ n + 8 := by dsimp [r]; omega
  have hn : 3 ≤ n + 8 := by omega
  have hlow := actualRelaxedJointDimension_rank_lower_bound
    (F n) hn hr hroom s 0 hs hsq le_rfl (by positivity)
  change 2 ^ (t + 1) - 1 ≤ actualRelaxedJointDimension (F n) hn s 0 at hlow
  have hp : 0 < (2 : ℕ) ^ t := by positivity
  rw [pow_succ] at hlow
  have hle : (2 : ℕ) ^ t ≤ actualRelaxedJointDimension (F n) hn s 0 := by omega
  have hnr : (n : ℝ) ≤ 4 * (r : ℝ) := by
    exact_mod_cast (show n ≤ 4 * r by dsimp [r]; omega)
  have hexponent : 3 * s ^ 2 * (n : ℝ) / 64 ≤ (t : ℝ) := by
    calc
      _ ≤ (3 * s ^ 2 / 8) * (r : ℝ) / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hnr (sq_nonneg s)]
      _ ≤ _ := Nat.le_ceil _
  calc
    _ ≤ Real.exp ((t : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      rw [show (3 * s ^ 2 * Real.log 2 / 64) * n =
        (3 * s ^ 2 * (n : ℝ) / 64) * Real.log 2 by ring]
      exact mul_le_mul_of_nonneg_right hexponent (Real.log_nonneg (by norm_num))
    _ = (2 : ℝ) ^ t := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := by
      change (2 : ℝ) ^ t ≤ (actualRelaxedJointDimension (F n) hn s 0 : ℝ)
      exact_mod_cast hle

private theorem fixed_slack_polynomial_majorant (F : SeedFamily)
    (s epsilon : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) (heps : 0 < epsilon) :
    ∃ K > (0 : ℝ), ∀ n, actualDimensionFamily F s n epsilon ≤ K * ((n : ℝ) + 9) ^ 2 := by
  let delta := RelaxedJointMetric.positiveSlackDelta s epsilon
  have hdelta : 0 < delta := (RelaxedJointMetric.positiveSlackDelta_spec s epsilon hs hsq heps).1
  refine ⟨5 + 16 / delta ^ 2, by positivity, fun n => ?_⟩
  let B := actualBitBudget (n + 8)
  have hb : (B : ℝ) ≤ ((n : ℝ) + 9) ^ 2 := by
    have hclog : Nat.clog 2 (n + 8) ≤ n + 8 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by
        have := Nat.lt_two_pow_self (n := n + 8)
        omega)
    have hB : B ≤ (n + 9) ^ 2 := by
      unfold B actualBitBudget
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast hB
  have hd := actualRelaxedJointDimension_le_constructed
    (F n) (by omega) s epsilon hs hsq heps
  change actualRelaxedJointDimension (F n) _ s epsilon ≤
    ⌈8 * ((B : ℝ) + 1) / delta ^ 2⌉₊ + 1 at hd
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8 * ((B : ℝ) + 1) / delta ^ 2 by positivity)
  have hx : 1 ≤ ((n : ℝ) + 9) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hfrac : 8 * ((B : ℝ) + 1) / delta ^ 2 ≤ 16 / delta ^ 2 * ((n : ℝ) + 9) ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg delta)
    linarith
  have hd' : actualDimensionFamily F s n epsilon ≤
      (⌈8 * ((B : ℝ) + 1) / delta ^ 2⌉₊ : ℝ) + 1 := by
    unfold actualDimensionFamily
    exact_mod_cast hd
  nlinarith

theorem tendsto_actualRetention_one (F : SeedFamily)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (n : ℕ) :
    Tendsto (actualRetention F s n) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by
  have hexact := (Real.exp_pos _).trans_le (exact_dimension_exponential_lower_bound F s hs hsq n)
  obtain ⟨delta, hd, hplateau⟩ := actualRelaxedJointDimension_plateau
    (F n) (by omega) s hs hsq
  apply tendsto_retentionRatio_one_of_plateau
    (fun n => actualDimensionFamily F s n 0) (actualDimensionFamily F s) n hexact.ne' delta hd
  intro epsilon heps hlt
  unfold actualDimensionFamily
  exact_mod_cast hplateau epsilon heps.le hlt

theorem tendsto_actualRetention_zero (F : SeedFamily)
    (s epsilon : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) (heps : 0 < epsilon) :
    Tendsto (fun n => actualRetention F s n epsilon) atTop (nhds 0) := by
  obtain ⟨K, hK, hmajor⟩ := fixed_slack_polynomial_majorant F s epsilon hs hsq heps
  let a := 3 * s ^ 2 * Real.log 2 / 64
  have ha : 0 < a := by dsimp [a]; positivity
  let upper (n : ℕ) := 4 * K * (n : ℝ) ^ 2 / Real.exp (a * n)
  have ht : Tendsto (fun x : ℝ => x ^ 2 / Real.exp (a * x)) atTop (nhds 0) :=
    (isLittleO_pow_exp_pos_mul_atTop 2 ha).tendsto_div_nhds_zero
  have hupper : Tendsto upper atTop (nhds 0) := by
    have h := (ht.comp tendsto_natCast_atTop_atTop).const_mul (4 * K)
    simpa [upper, Function.comp_def, mul_div_assoc] using h
  refine tendsto_zero_of_nonneg_le_tendsto_zero _ upper
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hupper ?_
  filter_upwards [eventually_ge_atTop (9 : ℕ)] with n hn
  have hex := exact_dimension_exponential_lower_bound F s hs hsq.le n
  have hpos := Real.exp_pos (a * n)
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hquad : ((n : ℝ) + 9) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hub : actualDimensionFamily F s n epsilon ≤ 4 * K * (n : ℝ) ^ 2 := by
    calc
      _ ≤ K * ((n : ℝ) + 9) ^ 2 := hmajor n
      _ ≤ K * (2 * (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hquad hK.le
      _ = _ := by ring
  exact retentionRatio_le_of_bounds (fun n => actualDimensionFamily F s n 0)
    (actualDimensionFamily F s) n epsilon (hpos.trans_le hex)
    (Nat.cast_nonneg _) hub hex hpos

/-- The inner-limit functions are witnessed explicitly, so neither order
requires a totalized limit at slack zero or at inadmissible sizes. -/
theorem actual_retention_iterated_limits (F : SeedFamily)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    (∃ inner : ℕ → ℝ,
      (∀ n, Tendsto (actualRetention F s n) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (inner n))) ∧
        Tendsto inner atTop (nhds 1)) ∧
    (∃ inner : ℝ → ℝ,
      (∀ epsilon > 0, Tendsto (fun n => actualRetention F s n epsilon) atTop (nhds (inner epsilon))) ∧
        Tendsto inner (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)) :=
  ⟨⟨fun _ => 1, tendsto_actualRetention_one F s hs hsq.le, tendsto_const_nhds⟩,
    ⟨fun _ => 0, fun epsilon => tendsto_actualRetention_zero F s epsilon hs hsq,
      tendsto_const_nhds⟩⟩

end

end ComposableWitnessGeometry.ActualSingularRelaxation

#print axioms ComposableWitnessGeometry.ActualSingularRelaxation.actualRelaxedJointDimension_plateau
#print axioms ComposableWitnessGeometry.ActualSingularRelaxation.exact_dimension_exponential_lower_bound
#print axioms ComposableWitnessGeometry.ActualSingularRelaxation.actual_retention_iterated_limits
