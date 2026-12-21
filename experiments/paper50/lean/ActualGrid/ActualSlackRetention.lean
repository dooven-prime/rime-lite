import ActualGrid.ActualSlackThresholds

/-! First-drop and retention results. These concern the joint contract only. -/

namespace ComposableWitnessGeometry.ActualSlackRetention

open ActualSlackThresholds ActualSlackScale ActualSlackContracts ActualSlackEstimates
open ActualSingularRelaxation ActualRelaxedDimension ActualRelaxedExistence
open SingularRelaxation (tendsto_zero_of_nonneg_le_tendsto_zero)
open Asymptotics Filter Set
open scoped Topology

noncomputable section

def exactRate (s : ℝ) : ℝ := 3 * s ^ 2 * Real.log 2 / 64

private theorem exactRate_pos {s : ℝ} (hs : 0 < s) : 0 < exactRate s := by
  unfold exactRate
  positivity

private theorem exact_ge (F : SeedFamily) (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (n : ℕ) :
    Real.exp (exactRate s * n) ≤ actualDimensionFamily F s n 0 :=
  exact_dimension_exponential_lower_bound F s hs hsq n

theorem critical_retention (F : SeedFamily) (n : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (1 : ℝ) / 2 ≤ actualRetention F (Real.sqrt 2) n e ∧
      actualRetention F (Real.sqrt 2) n e ≤ 1 := by
  obtain ⟨hl, hm, hu⟩ := critical_dimension_bounds (F n) (by omega) e he
  have hp : 0 < actualDimensionFamily F (Real.sqrt 2) n 0 :=
    (Real.exp_pos _).trans_le (exact_ge F (Real.sqrt 2) (by positivity) (by norm_num) n)
  dsimp [actualRetention, SingularRelaxation.retentionRatio]
  refine ⟨(le_div_iff₀ hp).2 ?_, (div_le_one hp).2 ?_⟩
  · have hh : actualSummaryCard (F n) ≤
        2 * actualRelaxedJointDimension (F n) (by omega) (Real.sqrt 2) e := by omega
    have hhr : (actualSummaryCard (F n) : ℝ) ≤ 2 * actualDimensionFamily F (Real.sqrt 2) n e := by
      unfold actualDimensionFamily
      exact_mod_cast hh
    have hur : actualDimensionFamily F (Real.sqrt 2) n 0 ≤ (actualSummaryCard (F n) : ℝ) := by
      unfold actualDimensionFamily
      exact_mod_cast hu
    linarith
  · unfold actualDimensionFamily
    exact_mod_cast hm

theorem retention_majorant (F : SeedFamily) (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ A > 0, ∀ (n : ℕ) (e : ℝ), 0 < e → e ≤ 1 / 2 →
      actualRetention F s n e ≤
        min 1 (A * (size n * Real.log (size n)) / (e ^ 2 * Real.exp (exactRate s * n))) := by
  obtain ⟨A, hA, hbound⟩ := uniform_slack_majorant s hs hsq
  refine ⟨A, hA, fun n e he he' => ?_⟩
  have h := exact_ge F s hs hsq.le n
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
  have hu := ((ht.comp tendsto_natCast_atTop_atTop).const_mul (4 * A))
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
    have hlog : Real.log (size n) ≤ 2 * n := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    have hh := mul_le_mul h hlog (by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ n + 8 by omega)) (by positivity : 0 ≤ 2 * (n : ℝ))
    calc
      _ ≤ A * (2 * (n : ℝ) * (2 * n)) := mul_le_mul_of_nonneg_left hh hA
      _ = _ := by ring

theorem retention_at_exponential_slack (F : SeedFamily) (s κ : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (hκ : 0 < κ) (hsmall : κ < exactRate s / 2) :
    Tendsto (fun n : ℕ => actualRetention F s n (Real.exp (-κ * n))) atTop (nhds 0) := by
  obtain ⟨A, hA, hmajor⟩ := retention_majorant F s hs hsq
  refine tendsto_zero_of_nonneg_le_tendsto_zero _ _ (fun _ => by
    unfold actualRetention SingularRelaxation.retentionRatio actualDimensionFamily
    positivity) (size_log_div_exp_tendsto A (exactRate s - 2 * κ) hA.le (by linarith)) ?_
  filter_upwards [eventually_ge_atTop ⌈Real.log 2 / κ⌉₊] with n hn
  have hh : Real.log 2 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hsmall' : Real.exp (-κ * n) ≤ 1 / 2 := by
    have hs := (div_le_iff₀ hκ).mp hh
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hh' := (hmajor n _ (Real.exp_pos _) hsmall').trans (min_le_right _ _)
  have hpower : Real.exp (-κ * n) ^ 2 * Real.exp (exactRate s * n) =
      Real.exp ((exactRate s - 2 * κ) * n) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hpower] at hh'
  exact hh'

def dropSlacks (F : SeedFamily) (s : ℝ) (n : ℕ) : Set ℝ :=
  {e | 0 < e ∧ actualDimensionFamily F s n e < actualDimensionFamily F s n 0}

/-- Used only with a nonempty drop set; the manuscript uses an extended-real
infimum to also cover sizes at which no drop ever occurs. -/
def firstDrop (F : SeedFamily) (s : ℝ) (n : ℕ) : ℝ := sInf (dropSlacks F s n)

theorem first_drop_upper_bound (F : SeedFamily) (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ A > 0, ∀ᶠ n in atTop, (dropSlacks F s n).Nonempty ∧
      0 < firstDrop F s n ∧
      firstDrop F s n ≤ Real.sqrt (A * (size n * Real.log (size n)) / actualDimensionFamily F s n 0) ∧
      firstDrop F s n ≤ Real.sqrt (A * (size n * Real.log (size n))) *
        Real.exp (-(exactRate s / 2) * n) := by
  obtain ⟨A, hA, hmajor⟩ := uniform_slack_majorant s hs hsq
  have hlim := size_log_div_exp_tendsto (2 * A) (exactRate s) (by positivity) (exactRate_pos hs)
  have hev := hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [hev] with n hn
  let X := size n * Real.log (size n)
  let D := actualDimensionFamily F s n 0
  let e := Real.sqrt ((2 * A) * X / D)
  have hX : 0 < X := by
    have hsize : (1 : ℝ) < size n := by exact_mod_cast (show 1 < n + 8 by omega)
    dsimp [X]
    exact mul_pos (zero_lt_one.trans hsize) (Real.log_pos hsize)
  have hex := exact_ge F s hs hsq.le n
  have hD : 0 < D := (Real.exp_pos _).trans_le hex
  have hey : 0 < (2 * A) * X / D := by positivity
  have he : 0 < e := Real.sqrt_pos.2 hey
  have he2 : e ^ 2 = (2 * A) * X / D := Real.sq_sqrt hey.le
  have he' : e ≤ 1 / 2 := by
    have hh := (div_le_div_of_nonneg_left (show 0 ≤ (2 * A) * X by positivity)
      (Real.exp_pos (exactRate s * n)) hex).trans hn.le
    nlinarith [he2]
  have hmaj : actualDimensionFamily F s n e ≤ A * X / e ^ 2 :=
    hmajor (n + 8) (F n) (by omega) e he he'
  have hdrop : e ∈ dropSlacks F s n := by
    refine ⟨he, ?_⟩
    have hEq : A * X / ((2 * A) * X / D) = D / 2 := by
      field_simp [hA.ne', hX.ne', hD.ne']
    rw [he2, hEq] at hmaj
    linarith
  obtain ⟨delta, hdelta, hp⟩ := actualRelaxedJointDimension_plateau (F n) (by omega) s hs hsq.le
  have hlow : ∀ t ∈ dropSlacks F s n, delta ≤ t := by
    intro t ht
    by_contra! h
    have hplat : actualDimensionFamily F s n t = D := by
      unfold D actualDimensionFamily
      exact_mod_cast hp t ht.1.le h
    exact ht.2.ne hplat
  have hfirst := csInf_le (show BddBelow (dropSlacks F s n) from ⟨delta, hlow⟩) hdrop
  refine ⟨⟨e, hdrop⟩, hdelta.trans_le (le_csInf ⟨e, hdrop⟩ hlow), hfirst, hfirst.trans ?_⟩
  dsimp [e]
  calc
    _ ≤ Real.sqrt ((2 * A) * X / Real.exp (exactRate s * n)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hex)
    _ = _ := by
      rw [Real.sqrt_div (by positivity), ← Real.exp_half, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

end

end ComposableWitnessGeometry.ActualSlackRetention
