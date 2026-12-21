import ActualGrid.ActualSlackEstimates

/-! Uniform logarithmic bounds from the finite grid and packing certificates. -/

namespace ComposableWitnessGeometry.ActualSlackScale

open ActualRelaxedExistence ActualRelaxedDimension ActualSlackContracts ActualSlackEstimates
open Filter Set
open scoped Topology

noncomputable section

def logSlack (e : ℝ) : ℝ := Real.log (1 / e)

theorem logSlack_nonneg {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 2) : 0 ≤ logSlack e :=
  Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))

theorem logSlack_eq {e : ℝ} (_he : 0 < e) : logSlack e = -Real.log e := by
  simp [logSlack]

private theorem log_size_ge_one {N : ℕ} (hN : 16 ≤ N) : 1 ≤ Real.log N := by
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ 4 by norm_num)
    (show (2 : ℝ) ^ 4 ≤ N by norm_num; exact_mod_cast hN)
  rw [Real.log_pow] at hh
  norm_num at hh h2
  linarith

theorem dimension_linear_log_lower (kind : Contract) {N : ℕ} [NeZero N]
    (F : Finset (ZMod N)) (hN : 16 ≤ N) (s e : ℝ)
    (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e) :
    ((N : ℝ) * Real.log N) / (4 * Real.log (1 + 2 / s)) ≤
      (dimension kind F (by omega) s e : ℝ) := by
  have hL : 0 < Real.log (1 + 2 / s) := Real.log_pos
    (lt_add_of_pos_right _ (div_pos (by norm_num) hs))
  have hpack := dimension_packing kind F (by omega) s e hs hsq he
  calc
    _ = ((N : ℝ) * Real.log N / 4) / Real.log (1 + 2 / s) := by ring
    _ ≤ Real.log (actualSummaryCard F) / Real.log (1 + 2 / s) :=
      div_le_div_of_nonneg_right (log_card_bounds F hN).1 hL.le
    _ ≤ _ := (Nat.le_ceil _).trans (by exact_mod_cast hpack)

private theorem log_dim_of_grid (kind : Contract) {N : ℕ} [NeZero N]
    (F : Finset (ZMod N)) (hn : 3 ≤ N) {r : ℕ} (hr : 2 ≤ r) (room : 4 * r ≤ N)
    (s e : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (he : 0 ≤ e)
    (hbudget : e ≤ (3 * s ^ 2 / 8) / (32 * (12 : ℝ) ^ r)) :
    (3 * s ^ 2 / 8) * (r : ℝ) / 2 * Real.log 2 ≤
      Real.log (dimension kind F hn s e) := by
  let t := ⌈(3 * s ^ 2 / 8) * (r : ℝ) / 2⌉₊
  have hh := dimension_grid kind F hn hr room s e hs hsq he hbudget
  change 2 ^ (t + 1) - 1 ≤ _ at hh
  rw [pow_succ] at hh
  have hpos : 0 < (2 : ℕ) ^ t := by positivity
  have hle : (2 : ℕ) ^ t ≤ dimension kind F hn s e := by omega
  have hlog := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ t by positivity)
    (show (2 : ℝ) ^ t ≤ (dimension kind F hn s e : ℝ) by exact_mod_cast hle)
  rw [Real.log_pow] at hlog
  exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg (by norm_num))).trans hlog

theorem uniform_log_dimension_bounds (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ k > 0, ∃ K > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] (F : Finset (ZMod N))
      (hn : 3 ≤ N) (kind : Contract) (e : ℝ), N₀ ≤ N → 0 < e → e ≤ 1 / 2 →
      k * (Real.log N + min (N : ℝ) (logSlack e)) ≤
        Real.log (dimension kind F hn s e) ∧
      Real.log (dimension kind F hn s e) ≤
        K * min ((N : ℝ) * Real.log N) (Real.log N + logSlack e) := by
  let beta := 3 * s ^ 2 / 8
  let D := 4 * Real.log (1 + 2 / s)
  let M := max (4 * Real.log 12) (2 * Real.log (32 / beta))
  let W := max 4 (2 * Real.log 12)
  let b := (beta * Real.log 2) / (4 * W)
  have hb0 : 0 < beta := by dsimp [beta]; positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right _ (div_pos (by norm_num) hs)))
  have h12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hM : 0 < M := (mul_pos (by norm_num : (0 : ℝ) < 4) h12).trans_le (le_max_left _ _)
  have hW : 0 < W := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hb : 0 < b := by dsimp [b]; positivity
  let k := min (1 / (2 * (1 + M))) (min (1 / 4) (b / 2))
  obtain ⟨A, hA, hmajor⟩ := uniform_slack_majorant s hs hsq
  let K := max 6 (|Real.log A| + 2)
  let N₀ := max 16 ⌈Real.exp (2 * |Real.log D|)⌉₊
  refine ⟨k, by dsimp [k]; positivity, K, (by norm_num : (0 : ℝ) < 6).trans_le
    (le_max_left _ _), N₀, ?_⟩
  intro N inst F hn kind e hsize he he'
  let L := logSlack e
  let d := dimension kind F hn s e
  have hN : 16 ≤ N := (le_max_left _ _).trans hsize
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN := log_size_ge_one hN
  have hL : 0 ≤ L := logSlack_nonneg he he'
  have hpack := dimension_linear_log_lower kind F hN s e hs hsq.le he.le
  have hlinear : (N : ℝ) / D ≤ (d : ℝ) := by
    exact (div_le_div_of_nonneg_right (by nlinarith) hD.le).trans hpack
  have hd : (0 : ℝ) < d := (div_pos hNpos hD).trans_le hlinear
  have hsize' : Real.exp (2 * |Real.log D|) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 ⌈Real.exp (2 * |Real.log D|)⌉₊).trans hsize)
  have hlogD := (Real.le_log_iff_exp_le hNpos).mpr hsize'
  have hstatic : Real.log N / 2 ≤ Real.log d := by
    have hh := Real.log_le_log (div_pos hNpos hD) hlinear
    rw [Real.log_div hNpos.ne' hD.ne'] at hh
    linarith [le_abs_self (Real.log D)]
  constructor
  · by_cases hsmall : L < M
    · have hm : min (N : ℝ) L ≤ M * Real.log N :=
        (min_le_right _ _).trans (by nlinarith)
      have hk : k ≤ 1 / (2 * (1 + M)) := min_le_left _ _
      calc
        _ ≤ (1 / (2 * (1 + M))) * ((1 + M) * Real.log N) := by
          apply mul_le_mul hk (by linarith) (by positivity) (by positivity)
        _ = Real.log N / 2 := by field_simp
        _ ≤ _ := hstatic
    · let z := min ((N : ℝ) / 4) (L / (2 * Real.log 12))
      let r := ⌊z⌋₊
      have hM' : M ≤ L := le_of_not_gt hsmall
      have hlarge : 2 ≤ z := by
        apply le_min
        · have hn' : (16 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        · exact (le_div_iff₀ (by positivity)).2
            (by linarith [(le_max_left (4 * Real.log 12) (2 * Real.log (32 / beta))).trans hM'])
      have hr : 2 ≤ r := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hlarge)
      have hfloor : (r : ℝ) ≤ z := Nat.floor_le (by linarith)
      have hroom : 4 * r ≤ N := by
        have hh := hfloor.trans (min_le_left _ _)
        exact_mod_cast (show 4 * (r : ℝ) ≤ N by linarith)
      have hlogBudget : Real.log (32 / beta) + (r : ℝ) * Real.log 12 ≤ L := by
        have hleft := (le_max_right (4 * Real.log 12) (2 * Real.log (32 / beta))).trans hM'
        have hright := (le_div_iff₀ (by positivity : 0 < 2 * Real.log 12)).1
          (hfloor.trans (min_le_right _ _))
        nlinarith
      have hbudget : e ≤ beta / (32 * (12 : ℝ) ^ r) := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_div hb0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow]
        change Real.log (32 / beta) + (r : ℝ) * Real.log 12 ≤ logSlack e at hlogBudget
        rw [logSlack_eq he] at hlogBudget
        rw [Real.log_div (by norm_num) hb0.ne'] at hlogBudget
        linarith
      have hg := log_dim_of_grid kind F hn hr hroom s e hs hsq.le he.le hbudget
      have hWl : 4 ≤ W := le_max_left _ _
      have hWr : 2 * Real.log 12 ≤ W := le_max_right _ _
      have hz : min (N : ℝ) L / W ≤ z := by
        apply le_min
        · exact (div_le_div_of_nonneg_right (min_le_left _ _) hW.le).trans
            (div_le_div_of_nonneg_left hNpos.le (by norm_num) hWl)
        · exact (div_le_div_of_nonneg_right (min_le_right _ _) hW.le).trans
            (div_le_div_of_nonneg_left hL (by positivity) hWr)
      have hr' : z / 2 ≤ (r : ℝ) := by linarith [Nat.lt_floor_add_one z]
      have hmin : b * min (N : ℝ) L ≤ Real.log d := by
        have ha := (div_le_div_of_nonneg_right hz (by norm_num : (0 : ℝ) ≤ 2)).trans hr'
        have hh := mul_le_mul_of_nonneg_left ha
          (show 0 ≤ beta * Real.log 2 / 2 by positivity)
        have hrew : b * min (N : ℝ) L =
            (beta * Real.log 2 / 2) * (min (N : ℝ) L / W / 2) := by dsimp [b]; ring
        rw [hrew]
        exact hh.trans (calc
          _ = (3 * s ^ 2 / 8) * (r : ℝ) / 2 * Real.log 2 := by dsimp [beta]; ring
          _ ≤ _ := hg)
      have hk₁ : k ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hk₂ : k ≤ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [mul_add]
      have h1 := mul_le_mul_of_nonneg_right hk₁ (show 0 ≤ Real.log N by linarith)
      have h2 := mul_le_mul_of_nonneg_right hk₂ (le_min hNpos.le hL)
      linarith
  · have hj := dimension_le_joint kind F hn s e hsq.le he.le
    have hcap := hj.trans ((actualRelaxedJointDimension_mono_epsilon F hn s 0 e hsq.le le_rfl he.le).trans
      (actualRelaxedJointDimension_le_exact_one_hot F hn s hsq.le))
    have hcard := (Real.log_le_log hd (show (d : ℝ) ≤ actualSummaryCard F by exact_mod_cast hcap)).trans
      (log_card_bounds F hN).2
    have hbuild : (d : ℝ) ≤ A * ((N : ℝ) * Real.log N) / e ^ 2 :=
      (show (d : ℝ) ≤ actualRelaxedJointDimension F hn s e by exact_mod_cast hj).trans
        (hmajor N F hn e he he')
    have hlog := Real.log_le_log hd hbuild
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hA.ne' (by positivity),
      Real.log_mul hNpos.ne' (by linarith : Real.log N ≠ 0), Real.log_pow] at hlog
    norm_num at hlog
    have hloglog := Real.log_le_sub_one_of_pos (show 0 < Real.log N by linarith)
    have hlogL : L = -Real.log e := logSlack_eq he
    have hlog' : Real.log d ≤ Real.log A + 2 * Real.log N + 2 * L := by linarith
    rw [mul_min_of_nonneg _ _ (le_of_lt ((by norm_num : (0 : ℝ) < 6).trans_le (le_max_left _ _)))]
    apply le_min
    · exact hcard.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hK : |Real.log A| + 2 ≤ K := le_max_right _ _
      have hh := mul_le_mul_of_nonneg_right hK (show 0 ≤ Real.log N + L by linarith)
      apply hlog'.trans
      apply le_trans _ hh
      have ha := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log N + L by linarith)
        (abs_nonneg (Real.log A))
      rw [mul_one] at ha
      nlinarith [le_abs_self (Real.log A)]

end

end ComposableWitnessGeometry.ActualSlackScale
