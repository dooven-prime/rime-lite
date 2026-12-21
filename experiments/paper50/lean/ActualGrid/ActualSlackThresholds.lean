import ActualGrid.ActualSlackScale

/-! The matching window and the two absolute complexity thresholds. -/

namespace ComposableWitnessGeometry.ActualSlackThresholds

open ActualSlackScale ActualSlackContracts ActualSingularRelaxation
open Asymptotics Filter

noncomputable section

abbrev size (n : ℕ) : ℝ := ((n + 8 : ℕ) : ℝ)

def dimensionProfile (kind : Contract) (F : SeedFamily) (s : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  dimension kind (F n) (by omega) s (e n)

def logProfile (kind : Contract) (F : SeedFamily) (s : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (dimensionProfile kind F s e n)

private theorem logSize_littleO : (fun n => Real.log (size n)) =o[atTop] size :=
  Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 8))

private theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

private theorem logSize_pos (n : ℕ) : 0 < Real.log (size n) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < n + 8 by omega)

theorem eventual_log_bounds (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2) :
    ∃ k > 0, ∃ K > 0, ∀ᶠ n in atTop,
      k * (Real.log (size n) + min (size n) (logSlack (e n))) ≤ logProfile kind F s e n ∧
      logProfile kind F s e n ≤
        K * min (size n * Real.log (size n)) (Real.log (size n) + logSlack (e n)) := by
  obtain ⟨k, hk, K, hK, N, hN⟩ := uniform_log_dimension_bounds s hs hsq
  refine ⟨k, hk, K, hK, ?_⟩
  filter_upwards [he, eventually_ge_atTop N] with n hn hsize
  exact hN (n + 8) (F n) (by omega) kind (e n) (by omega) hn.1 hn.2

theorem matching_window (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, Real.exp (-size n) ≤ e n ∧ e n ≤ 1 / 2) :
    logProfile kind F s e =Θ[atTop] (fun n => Real.log (size n) + logSlack (e n)) := by
  have he' : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2 :=
    he.mono fun n h => ⟨(Real.exp_pos _).trans_le h.1, h.2⟩
  obtain ⟨k, hk, K, hK, hh⟩ := eventual_log_bounds kind F s hs hsq e he'
  have step : ∀ᶠ n in atTop,
      k * (Real.log (size n) + logSlack (e n)) ≤ logProfile kind F s e n ∧
      logProfile kind F s e n ≤ K * (Real.log (size n) + logSlack (e n)) ∧
      0 ≤ Real.log (size n) + logSlack (e n) := by
    filter_upwards [he, he', hh] with n hn hn' hb
    have hd := (Real.log_le_log (Real.exp_pos _) hn.1)
    rw [Real.log_exp] at hd
    have hl : logSlack (e n) ≤ size n := by rw [logSlack_eq hn'.1]; linarith
    have hlow := hb.1
    rw [min_eq_right hl] at hlow
    exact ⟨hlow,
      hb.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le),
      add_nonneg (logSize_pos n).le (logSlack_nonneg hn'.1 hn'.2)⟩
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨K, step.mono fun n h => ?_⟩
    rw [Real.norm_of_nonneg h.2.2, Real.norm_of_nonneg ((mul_nonneg hk.le h.2.2).trans h.1)]
    exact h.2.1
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨1 / k, step.mono fun n h => ?_⟩
    rw [Real.norm_of_nonneg h.2.2, Real.norm_of_nonneg ((mul_nonneg hk.le h.2.2).trans h.1),
      one_div_mul_eq_div]
    exact (le_div_iff₀ hk).2 (by linarith)

theorem polynomial_threshold (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2) :
    logProfile kind F s e =O[atTop] (fun n => Real.log (size n)) ↔
      (fun n => logSlack (e n)) =O[atTop] (fun n => Real.log (size n)) := by
  obtain ⟨k, hk, K, hK, hb⟩ := eventual_log_bounds kind F s hs hsq e he
  constructor
  · intro hh
    obtain ⟨a, ha⟩ := Asymptotics.isBigO_iff.mp hh
    have hsml := logSize_littleO.bound (show 0 < k / (2 * (|a| + 1)) by positivity)
    refine Asymptotics.isBigO_iff.mpr ⟨a / k, ?_⟩
    filter_upwards [ha, hb, he, hsml] with n hD hB hE hS
    let P := Real.log (size n)
    let L := logSlack (e n)
    have hp : 0 < P := logSize_pos n
    have hl : 0 ≤ L := logSlack_nonneg hE.1 hE.2
    have hm : 0 ≤ min (size n) L := le_min (size_pos n).le hl
    have hd : 0 ≤ logProfile kind F s e n :=
      (mul_nonneg hk.le (add_nonneg hp.le hm)).trans hB.1
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg hp.le] at hD
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (size_pos n).le] at hS
    have hlt : a * P < k * size n := by
      have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2 * (|a| + 1) by positivity)
      have h' : 2 * (|a| + 1) * P ≤ k * size n := by
        calc
          _ ≤ _ := h
          _ = _ := by field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self a)) hp.le,
        mul_nonneg (abs_nonneg a) hp.le]
    have heq : min (size n) L = L := by
      apply min_eq_right
      by_contra! h
      rw [min_eq_left h.le] at hB
      have hh := hB.1.trans hD
      nlinarith
    have hfinal : k * L ≤ a * P := by
      have hh := hB.1.trans hD
      change k * (P + min (size n) L) ≤ a * P at hh
      rw [heq] at hh
      nlinarith
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp.le, div_mul_eq_mul_div]
    exact (le_div_iff₀ hk).2 (by simpa [mul_comm] using hfinal)
  · intro hh
    obtain ⟨a, ha⟩ := Asymptotics.isBigO_iff.mp hh
    refine Asymptotics.isBigO_iff.mpr ⟨K * (1 + a), ?_⟩
    filter_upwards [ha, hb, he] with n hL hB hE
    have hp := (logSize_pos n).le
    have hl := logSlack_nonneg hE.1 hE.2
    have hd : 0 ≤ logProfile kind F s e n :=
      (mul_nonneg hk.le (add_nonneg hp (le_min (size_pos n).le hl))).trans hB.1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hL
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg hp]
    calc
      _ ≤ K * (Real.log (size n) + logSlack (e n)) :=
        hB.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)
      _ ≤ K * (Real.log (size n) + a * Real.log (size n)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hL _) hK.le
      _ = _ := by ring

theorem subexponential_threshold (kind : Contract) (F : SeedFamily) (s : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 < 2) (e : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 0 < e n ∧ e n ≤ 1 / 2) :
    logProfile kind F s e =o[atTop] size ↔ (fun n => logSlack (e n)) =o[atTop] size := by
  obtain ⟨k, hk, K, hK, hb⟩ := eventual_log_bounds kind F s hs hsq e he
  constructor
  · intro hh
    refine Asymptotics.isLittleO_iff.mpr fun a ha => ?_
    have hh' := hh.bound (show 0 < k * min a (1 / 2) by positivity)
    filter_upwards [hh', hb, he] with n hD hB hE
    have hp := (logSize_pos n).le
    have hN := size_pos n
    have hl := logSlack_nonneg hE.1 hE.2
    have hd : 0 ≤ logProfile kind F s e n :=
      (mul_nonneg hk.le (add_nonneg hp (le_min hN.le hl))).trans hB.1
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg hN.le] at hD
    have hcap : min (size n) (logSlack (e n)) ≤ min a (1 / 2) * size n := by
      apply le_of_mul_le_mul_left _ hk
      have hh := hB.1.trans hD
      nlinarith [mul_nonneg hk.le hp]
    have hout : logSlack (e n) ≤ size n := by
      by_contra! h
      rw [min_eq_left h.le] at hcap
      have hh := hcap.trans (mul_le_mul_of_nonneg_right (min_le_right a (1 / 2)) hN.le)
      linarith
    rw [min_eq_right hout] at hcap
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hN.le]
    exact hcap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le)
  · intro hh
    refine Asymptotics.isLittleO_iff.mpr fun a ha => ?_
    have hsmall : 0 < a / (2 * K) := by positivity
    filter_upwards [hh.bound hsmall, logSize_littleO.bound hsmall, hb, he] with n hL hP hB hE
    have hp := (logSize_pos n).le
    have hN := (size_pos n).le
    have hl := logSlack_nonneg hE.1 hE.2
    have hd : 0 ≤ logProfile kind F s e n :=
      (mul_nonneg hk.le (add_nonneg hp (le_min hN hl))).trans hB.1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hN] at hL
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg hN] at hP
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg hN]
    calc
      _ ≤ K * (Real.log (size n) + logSlack (e n)) :=
        hB.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)
      _ ≤ K * (a / (2 * K) * size n + a / (2 * K) * size n) :=
        mul_le_mul_of_nonneg_left (add_le_add hP hL) hK.le
      _ = _ := by field_simp; ring

end

end ComposableWitnessGeometry.ActualSlackThresholds
