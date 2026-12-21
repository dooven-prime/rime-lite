import ActualGrid.ActualSlackContracts
import ActualGrid.ActualSingularRelaxation
import WitnessGeometry.NearCriticalSphere

/-! Cardinality, uniform construction, and critical packing on the actual carrier. -/

namespace ComposableWitnessGeometry.ActualSlackEstimates

open HistoryContextAlgebra ActualFactorialContexts ActualRelaxedExistence
open ActualRelaxedDimension ActualSlackContracts ActualSingularRelaxation RelaxedJointMetric
open Filter Set
open scoped Topology

noncomputable section

private theorem clog_real_le {N : ℕ} (hN : 2 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ Real.log N / Real.log 2 + 1 := by
  have hpow : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < (N : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (b := 2) (by decide) (by omega : 1 < N)
  apply le_of_lt
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Nat.cast_sub (Nat.clog_pos (by decide) (by omega : 1 < N))] at ht
  push_cast at ht
  linarith [(lt_div_iff₀ hl).2 ht]

theorem bitBudget_le {N : ℕ} (hN : 2 ≤ N) :
    (actualBitBudget N : ℝ) ≤ (6 / Real.log 2) * ((N : ℝ) * Real.log N) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ N by exact_mod_cast hN)
  have hg' : 1 ≤ Real.log N / Real.log 2 := (le_div_iff₀ hl).mpr (by simpa using hg)
  have hh := clog_real_le hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold actualBitBudget
  push_cast
  calc
    _ ≤ (2 * (N : ℝ)) * (3 * (Real.log N / Real.log 2)) := by
      apply mul_le_mul <;> first | positivity | linarith
    _ = _ := by ring

theorem log_factorial_lower {N : ℕ} (hN : 16 ≤ N) :
    (N : ℝ) * Real.log N / 4 ≤ Real.log N.factorial := by
  let m := N / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn3 : (N : ℝ) ≤ 3 * (m : ℝ) := by
    exact_mod_cast (show N ≤ 3 * m by dsimp [m]; omega)
  have hnm : (N : ℝ) / 2 ≤ (N - m : ℕ) := by
    have hh : N ≤ 2 * (N - m) := by dsimp [m]; omega
    have hh' : (N : ℝ) ≤ 2 * ((N - m : ℕ) : ℝ) := by exact_mod_cast hh
    linarith
  have hmN : m ≤ N := by dsimp [m]; omega
  have hp : m ^ (N - m) ≤ N.factorial :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans (Nat.factorial_mul_pow_sub_le_factorial hmN)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) ^ (N - m))
    (show (m : ℝ) ^ (N - m) ≤ (N.factorial : ℝ) by exact_mod_cast hp)
  rw [Real.log_pow] at hlog
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by dsimp [m]; omega)
  have hlm := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega))
    (show (N : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith [mul_nonneg (sub_nonneg.mpr hm3) hmpos.le])
  norm_num [Real.log_pow] at hlm
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hh := mul_le_mul hnm (show Real.log N / 2 ≤ Real.log m by linarith)
    (by positivity : 0 ≤ Real.log N / 2) (by positivity : 0 ≤ ((N - m : ℕ) : ℝ))
  nlinarith

theorem log_card_bounds {N : ℕ} [NeZero N] (F : Finset (ZMod N)) (hN : 16 ≤ N) :
    (N : ℝ) * Real.log N / 4 ≤ Real.log (actualSummaryCard F) ∧
    Real.log (actualSummaryCard F) ≤ 6 * ((N : ℝ) * Real.log N) := by
  have h3 : 3 ≤ N := by omega
  have hf : N.factorial ≤ actualSummaryCard F := by rw [actualSummaryCard_formula F h3]; omega
  constructor
  · exact (log_factorial_lower hN).trans (Real.log_le_log (by positivity) (by exact_mod_cast hf))
  · have htop := Real.log_le_log
      (show (0 : ℝ) < actualSummaryCard F by exact_mod_cast (Nat.factorial_pos N).trans_le hf)
      (show (actualSummaryCard F : ℝ) ≤ (2 : ℝ) ^ actualBitBudget N by
        exact_mod_cast actualSummaryCard_le_bitBudget F h3)
    rw [Real.log_pow] at htop
    have hh := mul_le_mul_of_nonneg_right (bitBudget_le (by omega : 2 ≤ N))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    calc
      _ ≤ _ := htop.trans hh
      _ = _ := by field_simp [hL]

private theorem delta_ge_linear (s e : ℝ) (hsq : s ^ 2 < 2) (he : 0 < e)
    (he' : e ≤ 1 / 2) :
    (1 - s ^ 2 / 2) * e ≤ positiveSlackDelta s e := by
  have hq : 0 < 1 - s ^ 2 / 2 := by linarith
  unfold positiveSlackDelta
  apply le_min
  · nlinarith
  · have hpos : 0 < (1 + e) ^ 2 := by positivity
    have heinv : e ≤ ((1 + e) ^ 2 - 1) / (1 + e) ^ 2 := by
      have hpoly : e * (1 + e) ^ 2 ≤ (1 + e) ^ 2 - 1 := by
        nlinarith [mul_nonneg he.le (show 0 ≤ 1 - e ^ 2 by
          nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')])]
      have haux := (le_div_iff₀ hpos).2 hpoly
      exact haux
    exact (mul_le_of_le_one_left he.le (by nlinarith [sq_nonneg s])).trans heinv

theorem uniform_slack_majorant (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ A > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (F : Finset (ZMod N)) (hN : 3 ≤ N)
      (e : ℝ), 0 < e → e ≤ 1 / 2 →
      (actualRelaxedJointDimension F hN s e : ℝ) ≤ A * ((N : ℝ) * Real.log N) / e ^ 2 := by
  let q := 1 - s ^ 2 / 2
  let T := 6 / Real.log 2
  have hT : 0 < T := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hq : 0 < q := by dsimp [q]; linarith
  refine ⟨2 + 8 * (T + 1) / q ^ 2, by positivity, ?_⟩
  intro N inst F hN e he he'
  let X := (N : ℝ) * Real.log N
  let delta := positiveSlackDelta s e
  have hd : 0 < delta := (positiveSlackDelta_spec s e hs hsq he).1
  have hB : (actualBitBudget N : ℝ) ≤ T * X := bitBudget_le (by omega)
  have hX : 1 ≤ X := by
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hl := Real.log_le_log (show (0 : ℝ) < 3 by norm_num) hN'
    have hlog3 : (1 : ℝ) / 2 ≤ Real.log 3 := by
      have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    unfold X
    nlinarith [mul_nonneg (sub_nonneg.mpr hN') (show 0 ≤ Real.log N - 1 / 2 by linarith)]
  have hbound := actualRelaxedJointDimension_le_constructed F hN s e hs hsq he
  change _ ≤ ⌈8 * ((actualBitBudget N : ℝ) + 1) / delta ^ 2⌉₊ + 1 at hbound
  have hbound' : (actualRelaxedJointDimension F hN s e : ℝ) ≤
      (⌈8 * ((actualBitBudget N : ℝ) + 1) / delta ^ 2⌉₊ : ℝ) + 1 := by exact_mod_cast hbound
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 8 * ((actualBitBudget N : ℝ) + 1) / delta ^ 2 by positivity)
  have hde : q * e ≤ delta := delta_ge_linear s e hsq he he'
  have hz : (0 : ℝ) < e ^ 2 := by positivity
  have he2 : e ^ 2 ≤ 1 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
  calc
    _ ≤ 2 + 8 * ((actualBitBudget N : ℝ) + 1) / delta ^ 2 := by linarith
    _ ≤ 2 + 8 * ((T + 1) * X) / (q * e) ^ 2 := by
      gcongr
      · nlinarith
    _ ≤ _ := by
      apply (le_div_iff₀ hz).2
      rw [add_mul, mul_pow, div_mul_eq_mul_div, mul_div_assoc]
      have hh : e ^ 2 / (q ^ 2 * e ^ 2) = 1 / q ^ 2 := by field_simp
      rw [hh]
      calc
        _ ≤ 2 * X + 8 * ((T + 1) * X) * (1 / q ^ 2) := by linarith
        _ = _ := by ring

theorem critical_dimension_bounds {N : ℕ} [NeZero N] (F : Finset (ZMod N))
    (hn : 3 ≤ N) (e : ℝ) (he : 0 ≤ e) :
    (actualSummaryCard F + 1) / 2 ≤ actualRelaxedJointDimension F hn (Real.sqrt 2) e ∧
      actualRelaxedJointDimension F hn (Real.sqrt 2) e ≤
        actualRelaxedJointDimension F hn (Real.sqrt 2) 0 ∧
      actualRelaxedJointDimension F hn (Real.sqrt 2) 0 ≤ actualSummaryCard F := by
  classical
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 2 ≤ actualSummaryCard F := by
    have h := Nat.factorial_le (by omega : 2 ≤ N)
    rw [actualSummaryCard_formula F hn]
    have hh : 2 ≤ N.factorial := by simpa using h
    omega
  let : Finite (ActualMinimalSummary F) := (Nat.card_pos_iff.mp (by
    change 0 < actualSummaryCard F
    omega)).2
  let : Fintype (ActualMinimalSummary F) := Fintype.ofFinite _
  let d := actualRelaxedJointDimension F hn (Real.sqrt 2) e
  obtain ⟨E, _, hb, hg, _⟩ := actualRelaxedJointDimension_attained F hn (Real.sqrt 2) e hs.le he
  let X : Matrix (ActualMinimalSummary F) (Fin d) ℝ := fun x j => (E x).ofLp j
  have hx (x : ActualMinimalSummary F) : ∑ j, (X x j) ^ 2 ≤ 1 := by
    change ∑ j, ((E x).ofLp j) ^ 2 ≤ 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    simpa using pow_le_pow_left₀ (norm_nonneg (E x)) (hb x) 2
  have hy (x y : ActualMinimalSummary F) (hxy : x ≠ y) :
      2 ≤ ∑ j, (X x j - X y j) ^ 2 := by
    have hh := hg hxy
    rw [hs, dist_eq_norm, EuclideanSpace.real_norm_sq_eq] at hh
    exact hh
  have hcard : Fintype.card (ActualMinimalSummary F) = actualSummaryCard F := by
    simp [actualSummaryCard]
  have hh := WitnessGeometry.NearCriticalSphere.finite_family_dimension_lower_bound_at_orthogonality
    X (hcard ▸ hc) hx hy
  rw [hcard, Fintype.card_fin] at hh
  exact ⟨hh, actualRelaxedJointDimension_mono_epsilon F hn (Real.sqrt 2) 0 e hs.le le_rfl he,
    actualRelaxedJointDimension_le_exact_one_hot F hn (Real.sqrt 2) hs.le⟩

end

end ComposableWitnessGeometry.ActualSlackEstimates
