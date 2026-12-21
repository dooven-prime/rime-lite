import ActualGrid.ActualSlackRetention
import ActualGrid.OneHotFactorDimension

/-! Fixed slack, exponential schedules, and the carrier's factorial scale. -/

namespace ComposableWitnessGeometry.ActualSlackConsequences

open ActualSlackScale ActualSlackEstimates ActualSlackContracts ActualSlackThresholds
open ActualRelaxedExistence ActualRelaxedDimension ActualSingularRelaxation
open HistoryContextAlgebra ActualFactorialContexts OneHotFactorDimension
open Filter Asymptotics

noncomputable section

private theorem theta_of_bounds {f g : ℕ → ℝ} {a A : ℝ} (ha : 0 < a) (_hA : 0 < A)
    (h : ∀ᶠ n in atTop, 0 ≤ g n ∧ a * g n ≤ f n ∧ f n ≤ A * g n) :
    f =Θ[atTop] g := by
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨A, h.mono fun n hn => ?_⟩
    rw [Real.norm_of_nonneg hn.1, Real.norm_of_nonneg ((mul_nonneg ha.le hn.1).trans hn.2.1)]
    exact hn.2.2
  · refine Asymptotics.isBigO_iff.mpr ⟨1 / a, h.mono fun n hn => ?_⟩
    rw [Real.norm_of_nonneg hn.1, Real.norm_of_nonneg ((mul_nonneg ha.le hn.1).trans hn.2.1),
      one_div_mul_eq_div]
    exact (le_div_iff₀ ha).2 (by simpa [mul_comm] using hn.2.1)

theorem log_carrier_theta (F : SeedFamily) :
    (fun n => Real.log (actualSummaryCard (F n))) =Θ[atTop] (fun n => size n * Real.log (size n)) := by
  apply theta_of_bounds (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 6)
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
  obtain ⟨hl, hu⟩ := log_card_bounds (F n) (by omega)
  have hlog : 0 ≤ Real.log (size n) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n + 8 by omega))
  exact ⟨by positivity, by rwa [one_div_mul_eq_div], hu⟩

theorem fixed_slack_dimension_theta (kind : Contract) (F : SeedFamily) (s e : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (he : 0 < e) :
    dimensionProfile kind F s (fun _ => e) =Θ[atTop] (fun n => size n * Real.log (size n)) := by
  obtain ⟨A, hA, hw⟩ := uniform_slack_majorant s hs hsq
  let e₀ := min e (1 / 2)
  let D := 4 * Real.log (1 + 2 / s)
  have hD : 0 < D := by
    exact mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right _ (div_pos (by norm_num) hs)))
  have he₀ : 0 < e₀ := lt_min he (by norm_num)
  apply theta_of_bounds (one_div_pos.mpr hD) (show 0 < A / e₀ ^ 2 by positivity)
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
  refine ⟨mul_nonneg (by unfold size; positivity) (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ n + 8 by omega))), ?_, ?_⟩
  · rw [one_div_mul_eq_div]
    exact dimension_linear_log_lower kind (F n) (by omega) s e hs hsq.le he.le
  · have hj := dimension_le_joint kind (F n) (by omega) s e hsq.le he.le
    have hm := actualRelaxedJointDimension_mono_epsilon (F n) (by omega) s e₀ e
      hsq.le he₀.le (min_le_left _ _)
    have hh : dimensionProfile kind F s (fun _ => e) n ≤
        actualRelaxedJointDimension (F n) (by omega) s e₀ := by
      unfold dimensionProfile
      exact_mod_cast hj.trans hm
    have hmaj := hw (n + 8) (F n) (by omega) e₀ he₀ (min_le_right _ _)
    exact hh.trans (hmaj.trans_eq (by ring))

private theorem eventually_dimension_ge_one (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2) :
    ∀ᶠ n in atTop, 1 ≤ dimensionProfile kind F s e n := by
  filter_upwards [he, eventually_ge_atTop (8 : ℕ)] with n hn hN
  have hp : 1 < size n := by exact_mod_cast (show 1 < n + 8 by omega)
  have h := dimension_linear_log_lower kind (F n) (by omega) s (e n) hs hsq.le hn.1.le
  have hd : 0 < dimensionProfile kind F s e n :=
    (div_pos (mul_pos (zero_lt_one.trans hp) (Real.log_pos hp))
      (mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right _ (div_pos (by norm_num) hs))))).trans_le h
  unfold dimensionProfile at *
  exact_mod_cast (show 1 ≤ dimension kind (F n) (by omega) s (e n) by exact_mod_cast hd)

theorem polynomial_dimension_iff (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2) :
    (∃ p : ℝ, ∀ᶠ n in atTop, dimensionProfile kind F s e n ≤ size n ^ p) ↔
      (fun n => logSlack (e n)) =O[atTop] (fun n => Real.log (size n)) := by
  rw [← polynomial_threshold kind F s hs hsq e he]
  have hp (n : ℕ) : 1 < size n := by exact_mod_cast (show 1 < n + 8 by omega)
  have hh := eventually_dimension_ge_one kind F s hs hsq e he
  constructor
  · rintro ⟨p, h⟩
    refine Asymptotics.isBigO_iff.mpr ⟨p, ?_⟩
    filter_upwards [h, hh] with n hb hd
    have hd' := zero_lt_one.trans_le hd
    have hl := Real.log_le_log hd' hb
    rw [Real.log_rpow (zero_lt_one.trans (hp n))] at hl
    change ‖Real.log (dimensionProfile kind F s e n)‖ ≤ p * ‖Real.log (size n)‖
    rwa [Real.norm_of_nonneg (Real.log_nonneg hd),
      Real.norm_of_nonneg (Real.log_pos (hp n)).le]
  · intro h
    obtain ⟨p, h⟩ := Asymptotics.isBigO_iff.mp h
    refine ⟨p, ?_⟩
    filter_upwards [h, hh] with n hb hd
    have hn := zero_lt_one.trans (hp n)
    apply (Real.log_le_log_iff (zero_lt_one.trans_le hd) (Real.rpow_pos_of_pos hn p)).mp
    rw [Real.log_rpow hn]
    change ‖Real.log (dimensionProfile kind F s e n)‖ ≤ p * ‖Real.log (size n)‖ at hb
    rwa [Real.norm_of_nonneg (Real.log_nonneg hd),
      Real.norm_of_nonneg (Real.log_pos (hp n)).le] at hb

theorem subexponential_dimension_iff (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2) :
    (∀ a > (0 : ℝ), ∀ᶠ n in atTop, dimensionProfile kind F s e n ≤ Real.exp (a * size n)) ↔
      (fun n => logSlack (e n)) =o[atTop] size := by
  rw [← subexponential_threshold kind F s hs hsq e he]
  have hp (n : ℕ) : 0 < size n := by exact_mod_cast (show 0 < n + 8 by omega)
  have hh := eventually_dimension_ge_one kind F s hs hsq e he
  constructor
  · intro h
    refine Asymptotics.isLittleO_iff.mpr fun a ha => ?_
    filter_upwards [h a ha, hh] with n hb hd
    have hl := Real.log_le_log (zero_lt_one.trans_le hd) hb
    rw [Real.log_exp] at hl
    change ‖Real.log (dimensionProfile kind F s e n)‖ ≤ a * ‖size n‖
    rwa [Real.norm_of_nonneg (Real.log_nonneg hd), Real.norm_of_nonneg (hp n).le]
  · intro h a ha
    filter_upwards [h.bound ha, hh] with n hb hd
    change ‖Real.log (dimensionProfile kind F s e n)‖ ≤ a * ‖size n‖ at hb
    rw [Real.norm_of_nonneg (Real.log_nonneg hd), Real.norm_of_nonneg (hp n).le] at hb
    exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le hd)).mp hb

theorem log_exponential_schedule_theta (kind : Contract) (F : SeedFamily) (s κ : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (hκ : 0 < κ) :
    logProfile kind F s (fun n => Real.exp (-κ * n)) =Θ[atTop] size := by
  let e (n : ℕ) := Real.exp (-κ * n)
  have he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop ⌈Real.log 2 / κ⌉₊] with n hn
    have hh : Real.log 2 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h := (div_le_iff₀ hκ).mp hh
    refine ⟨Real.exp_pos _, ?_⟩
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  obtain ⟨k, hk, K, hK, hb⟩ := eventual_log_bounds kind F s hs hsq e he
  apply theta_of_bounds (show 0 < k * min 1 (κ / 2) by positivity)
    (show 0 < K * (1 + κ) by positivity)
  filter_upwards [hb, eventually_ge_atTop (8 : ℕ)] with n hh hn
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hsize : size n = (n : ℝ) + 8 := by simp
  have hL : logSlack (e n) = κ * n := by rw [logSlack_eq (Real.exp_pos _)]; simp
  have hp : 0 < size n := by unfold size; positivity
  have hlog := Real.log_le_sub_one_of_pos hp
  have hlog' := Real.log_nonneg (show 1 ≤ size n by linarith)
  have hmin : min 1 (κ / 2) * size n ≤ min (size n) (logSlack (e n)) := by
    apply le_min
    · simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (κ / 2)) hp.le
    · have h := mul_le_mul_of_nonneg_right (min_le_right 1 (κ / 2)) hp.le
      rw [hL]
      nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hn')]
  refine ⟨hp.le, ?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hmin.trans (by linarith)) hk.le).trans hh.1
  · apply hh.2.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply (min_le_right _ _).trans
    rw [hL]
    nlinarith [mul_nonneg hκ.le (show 0 ≤ size n - n by linarith)]

theorem factorial_factor_growth {N d : ℕ} (hN : 32 ≤ N) (hd : (N / 2).factorial ≤ d) :
    (N : ℝ) * Real.log N / 24 ≤ Real.log d := by
  let m := N / 2
  have hM : 16 ≤ m := by dsimp [m]; omega
  have hm : (N : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show N ≤ 3 * m by dsimp [m]; omega)
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (N : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (m : ℝ) by positivity)]
  have hl := Real.log_le_log hp hpow
  norm_num [Real.log_pow] at hl
  have hf := log_factorial_lower hM
  have hg := Real.log_le_log (by positivity : (0 : ℝ) < (m.factorial : ℝ))
    (show (m.factorial : ℝ) ≤ (d : ℝ) by exact_mod_cast hd)
  have hln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hh := mul_le_mul (show (N : ℝ) / 3 ≤ (m : ℝ) by linarith)
    (show Real.log N / 2 ≤ Real.log m by linarith) (by positivity)
    (show (0 : ℝ) ≤ m by positivity)
  nlinarith

theorem actual_oneHot_log_dimension_lower {N : ℕ} [NeZero N]
    (F : Finset (ZMod N)) (hn : 32 ≤ N)
    {J : Type*} [Fintype J] (Q : J → Type*) [∀ j, Fintype (Q j)]
    (weight : J → ℝ) (hweight : ∀ j, 0 ≤ weight j)
    (factor : ∀ j, ActualMinimalSummary F → Q j)
    (updateP updateD : ∀ j, Q j → Q j)
    (compatibleP : ∀ j, 0 < weight j → ∀ x,
      factor j (actualMul F (by omega) (wordSummary F [.p]) x) = updateP j (factor j x))
    (compatibleD : ∀ j, 0 < weight j → ∀ x,
      factor j (actualMul F (by omega) (wordSummary F [.d]) x) = updateD j (factor j x))
    (injective : Function.Injective (weightedOneHotCode Q weight factor)) :
    (N : ℝ) * Real.log N / 24 ≤ Real.log (Module.finrank ℝ ((Σ j, Q j) → ℝ)) :=
  factorial_factor_growth hn (weightedOneHot_factorial_dimension_bound F (by omega)
    Q weight hweight factor updateP updateD compatibleP compatibleD injective)

end

end ComposableWitnessGeometry.ActualSlackConsequences
