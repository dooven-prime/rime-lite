import ActualGrid.ActualSlackRetention
import ComposableWitnessGeometry.ZeroSlackComparisonRank
import ComposableWitnessGeometry.CriticalOrthoplex

/-! The zero-slack rank improvement, its strengthened retention rates,
and the exact critical-gap optimum on the actual circular-history carrier. -/

namespace ComposableWitnessGeometry.ActualRefinements

open Matrix Filter Set Asymptotics HistoryContextAlgebra
open ActualFactorialContexts ActualRelaxedDimension ActualRelaxedExistence
open ActualRelaxedRankBound ActualSingularRelaxation ActualSlackRetention
open ActualSlackEstimates ActualSlackContracts ActualSlackThresholds
open RelaxedJointDimension ZeroSlackComparisonRank CriticalOrthoplex
open WitnessGeometry.ActualComparisonGrid (exists_actual_comparison_grid)
open WitnessGeometry.ComparisonGramRank
open SingularRelaxation (tendsto_zero_of_nonneg_le_tendsto_zero)
open scoped Topology

noncomputable section

theorem actual_exact_right_embedding_rank_lower_bound {n r d : ℕ} [NeZero n]
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (hr : 2 ≤ r) (room : 4 * r ≤ n)
    (s : ℝ) (hs : 0 < s)
    (E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d))
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hgap : ∀ ⦃x y⦄, x ≠ y → s ^ 2 ≤ dist (E x) (E y) ^ 2)
    (hcontract : ∀ x x' y,
      dist (E (actualMul F hn x y)) (E (actualMul F hn x' y)) ^ 2 ≤
        dist (E x) (E x') ^ 2) :
    2 ^ (⌈(3 * s ^ 2 / 8) * r⌉₊ + 1) - 1 ≤ d := by
  classical
  let : NeZero r := ⟨by omega⟩
  obtain ⟨label, L, G, hG⟩ := exists_actual_comparison_grid F hn hr room
  let X : Matrix (Grid (Fin r)) (Fin d) ℝ := fun x j => (E (G.state x)).ofLp j
  have hdist (x y : Grid (Fin r)) :
      squaredDistance X x y = dist (E (G.state x)) (E (G.state y)) ^ 2 := by
    rw [squaredDistance, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hXball (x : Grid (Fin r)) : (∑ j, (X x j) ^ 2) ≤ 1 := by
    change (∑ j, ((E (G.state x)).ofLp j) ^ 2) ≤ 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    simpa using pow_le_pow_left₀ (norm_nonneg (E (G.state x))) (hball (G.state x)) 2
  have hXgap (x y : Grid (Fin r)) (hxy : x ≠ y) : s ^ 2 ≤ squaredDistance X x y := by
    rw [hdist]
    exact hgap (fun h => hxy (hG h))
  have hXcomparison (x y u v : Grid (Fin r)) (hc : comparison x y = comparison u v) :
      squaredDistance X x y = squaredDistance X u v := by
    rw [hdist, hdist]
    have hvariation := ActualRelaxedComparisonGrid.actual_comparison_distance_variation_of_right
      F hn 0 le_rfl E hball (by simpa using hcontract) room hn G hc
    have heq : dist (E (G.state x)) (E (G.state y)) ^ 2 -
        dist (E (G.state u)) (E (G.state v)) ^ 2 = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa using hvariation) (abs_nonneg _))
    exact sub_eq_zero.mp heq
  simpa using card_width_lower_bound_of_gap_and_exact_comparison
    X (s ^ 2) (by positivity) hXball hXgap hXcomparison

theorem actualRelaxedJointDimension_exact_rank_lower_bound {n r : ℕ} [NeZero n]
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (hr : 2 ≤ r) (room : 4 * r ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) :
    2 ^ (⌈(3 * s ^ 2 / 8) * r⌉₊ + 1) - 1 ≤ actualRelaxedJointDimension F hn s 0 := by
  obtain ⟨E, _, hball, hgap, hcontract⟩ := actualRelaxedJointDimension_attained F hn s 0 hsq le_rfl
  apply actual_exact_right_embedding_rank_lower_bound F hn hr room s hs E hball hgap
  intro x x' y
  simpa using hcontract x x' y y

def strengthenedExactRate (s : ℝ) : ℝ := 3 * s ^ 2 * Real.log 2 / 32

theorem exact_dimension_strengthened_exponential_lower_bound (F : SeedFamily)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (n : ℕ) :
    Real.exp (strengthenedExactRate s * n) ≤ actualDimensionFamily F s n 0 := by
  let r := (n + 8) / 4
  let t := ⌈(3 * s ^ 2 / 8) * (r : ℝ)⌉₊
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hroom : 4 * r ≤ n + 8 := by dsimp [r]; omega
  have hn : 3 ≤ n + 8 := by omega
  have hlow := actualRelaxedJointDimension_exact_rank_lower_bound (F n) hn hr hroom s hs hsq
  change 2 ^ (t + 1) - 1 ≤ actualRelaxedJointDimension (F n) hn s 0 at hlow
  have hp : 0 < (2 : ℕ) ^ t := by positivity
  rw [pow_succ] at hlow
  have hle : (2 : ℕ) ^ t ≤ actualRelaxedJointDimension (F n) hn s 0 := by omega
  have hnr : (n : ℝ) ≤ 4 * (r : ℝ) := by
    exact_mod_cast (show n ≤ 4 * r by dsimp [r]; omega)
  have hexponent : 3 * s ^ 2 * (n : ℝ) / 32 ≤ (t : ℝ) := by
    calc
      _ ≤ (3 * s ^ 2 / 8) * (r : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hnr (sq_nonneg s)]
      _ ≤ _ := Nat.le_ceil _
  calc
    _ ≤ Real.exp ((t : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      rw [show strengthenedExactRate s * n =
        (3 * s ^ 2 * (n : ℝ) / 32) * Real.log 2 by unfold strengthenedExactRate; ring]
      exact mul_le_mul_of_nonneg_right hexponent (Real.log_nonneg (by norm_num))
    _ = (2 : ℝ) ^ t := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := by
      change (2 : ℝ) ^ t ≤ (actualRelaxedJointDimension (F n) hn s 0 : ℝ)
      exact_mod_cast hle

theorem strengthened_retention_majorant (F : SeedFamily) (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ A > 0, ∀ (n : ℕ) (e : ℝ), 0 < e → e ≤ 1 / 2 →
      actualRetention F s n e ≤
        min 1 (A * (size n * Real.log (size n)) /
          (e ^ 2 * Real.exp (strengthenedExactRate s * n))) := by
  obtain ⟨A, hA, hbound⟩ := uniform_slack_majorant s hs hsq
  refine ⟨A, hA, fun n e he he' => ?_⟩
  have h := exact_dimension_strengthened_exponential_lower_bound F s hs hsq.le n
  have hp := (Real.exp_pos _).trans_le h
  have hb := hbound (n + 8) (F n) (by omega) e he he'
  dsimp [actualRetention, SingularRelaxation.retentionRatio]
  apply le_min
  · apply (div_le_one hp).2
    unfold actualDimensionFamily
    exact_mod_cast actualRelaxedJointDimension_mono_epsilon (F n) (by omega)
      s 0 e hsq.le le_rfl he.le
  · rw [← div_div]
    exact div_le_div₀ (by positivity) hb (Real.exp_pos _) h

private theorem size_log_div_exp_tendsto (A a : ℝ) (hA : 0 ≤ A) (ha : 0 < a) :
    Tendsto (fun n : ℕ => A * (size n * Real.log (size n)) / Real.exp (a * n))
      atTop (nhds 0) := by
  have ht : Tendsto (fun x : ℝ => x ^ 2 / Real.exp (a * x)) atTop (nhds 0) :=
    (isLittleO_pow_exp_pos_mul_atTop 2 ha).tendsto_div_nhds_zero
  have hu := (ht.comp tendsto_natCast_atTop_atTop).const_mul (4 * A)
  have hu' : Tendsto (fun n : ℕ => 4 * A * (n : ℝ) ^ 2 / Real.exp (a * n)) atTop (nhds 0) := by
    simpa [Function.comp_def, mul_div_assoc] using hu
  refine tendsto_zero_of_nonneg_le_tendsto_zero _ _ (fun n => ?_) hu' ?_
  · have hl : 0 ≤ Real.log (size n) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n + 8 by omega))
    positivity
  · filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have h : size n ≤ 2 * (n : ℝ) := by unfold size; push_cast; linarith
    have hpos : 0 < size n := by unfold size; positivity
    have hlog : Real.log (size n) ≤ size n := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    calc
      _ ≤ A * (size n) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hA
        nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
      _ ≤ A * (2 * (n : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring

theorem strengthened_retention_at_exponential_slack (F : SeedFamily) (s κ : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (hκ : 0 < κ) (hsmall : κ < strengthenedExactRate s / 2) :
    Tendsto (fun n : ℕ => actualRetention F s n (Real.exp (-κ * n))) atTop (nhds 0) := by
  obtain ⟨A, hA, hmajor⟩ := strengthened_retention_majorant F s hs hsq
  refine tendsto_zero_of_nonneg_le_tendsto_zero _ _ (fun _ => by
    unfold actualRetention SingularRelaxation.retentionRatio actualDimensionFamily
    positivity) (size_log_div_exp_tendsto A (strengthenedExactRate s - 2 * κ) hA.le (by linarith)) ?_
  filter_upwards [eventually_ge_atTop ⌈Real.log 2 / κ⌉₊] with n hn
  have hh : Real.log 2 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hsmall' : Real.exp (-κ * n) ≤ 1 / 2 := by
    have hs := (div_le_iff₀ hκ).mp hh
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hh' := (hmajor n _ (Real.exp_pos _) hsmall').trans (min_le_right _ _)
  have hpower : Real.exp (-κ * n) ^ 2 * Real.exp (strengthenedExactRate s * n) =
      Real.exp ((strengthenedExactRate s - 2 * κ) * n) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hpower] at hh'
  exact hh'

theorem strengthened_first_drop_upper_bound (F : SeedFamily) (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ A > 0, ∀ᶠ n in atTop, (dropSlacks F s n).Nonempty ∧
      0 < firstDrop F s n ∧
      firstDrop F s n ≤ Real.sqrt (A * (size n * Real.log (size n)) / actualDimensionFamily F s n 0) ∧
      firstDrop F s n ≤ Real.sqrt (A * (size n * Real.log (size n))) *
        Real.exp (-(strengthenedExactRate s / 2) * n) := by
  obtain ⟨A, hA, hev⟩ := first_drop_upper_bound F s hs hsq
  refine ⟨A, hA, ?_⟩
  filter_upwards [hev] with n hn
  have hlog : 0 ≤ Real.log (size n) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ n + 8 by omega))
  have hnum : 0 ≤ A * (size n * Real.log (size n)) := by positivity
  refine ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.1.trans ?_⟩
  calc
    _ ≤ Real.sqrt (A * (size n * Real.log (size n)) / Real.exp (strengthenedExactRate s * n)) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_left hnum (Real.exp_pos _)
        (exact_dimension_strengthened_exponential_lower_bound F s hs hsq.le n)
    _ = _ := by
      rw [Real.sqrt_div hnum, ← Real.exp_half, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

theorem actualRelaxedJointDimension_critical_eq {n : ℕ} [NeZero n]
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (epsilon : ℝ)
    (hepsilon : Real.sqrt 2 - 1 ≤ epsilon) :
    actualRelaxedJointDimension F hn (Real.sqrt 2) epsilon = (actualSummaryCard F + 1) / 2 := by
  classical
  have hc : 2 ≤ actualSummaryCard F := by
    have h := Nat.factorial_le (by omega : 2 ≤ n)
    rw [actualSummaryCard_formula F hn]
    have hh : 2 ≤ n.factorial := by simpa using h
    omega
  let : Finite (ActualMinimalSummary F) := (Nat.card_pos_iff.mp (by
    change 0 < actualSummaryCard F
    omega)).2
  let : Fintype (ActualMinimalSummary F) := Fintype.ofFinite _
  have hcard : Fintype.card (ActualMinimalSummary F) = actualSummaryCard F := by simp [actualSummaryCard]
  simpa [actualRelaxedJointDimension, hcard] using
    relaxedJointDimension_critical_eq (actualMul F hn) (hcard ▸ hc) epsilon hepsilon

end

end ComposableWitnessGeometry.ActualRefinements

#print axioms ComposableWitnessGeometry.ActualRefinements.actual_exact_right_embedding_rank_lower_bound
#print axioms ComposableWitnessGeometry.ActualRefinements.actualRelaxedJointDimension_exact_rank_lower_bound
#print axioms ComposableWitnessGeometry.ActualRefinements.exact_dimension_strengthened_exponential_lower_bound
#print axioms ComposableWitnessGeometry.ActualRefinements.strengthened_retention_majorant
#print axioms ComposableWitnessGeometry.ActualRefinements.strengthened_retention_at_exponential_slack
#print axioms ComposableWitnessGeometry.ActualRefinements.strengthened_first_drop_upper_bound
#print axioms ComposableWitnessGeometry.ActualRefinements.actualRelaxedJointDimension_critical_eq
