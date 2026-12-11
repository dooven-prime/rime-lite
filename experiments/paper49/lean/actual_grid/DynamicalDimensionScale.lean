import ActualRankBudget
import DynamicalLowerBound
import WitnessGeometry.NearCriticalSphere

/-! Minimum static and dynamical dimensions of the frozen XLVIII quotient. -/

namespace WitnessGeometry.DynamicalDimensionScale

open HistoryContextAlgebra ActualComparisonGrid ActualRankBudget
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {n : ℕ} [NeZero n]

def StaticCode (F : Finset (ZMod n)) (s : ℝ) (d : ℕ) : Prop :=
  ∃ E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d),
    (∀ x, ‖E x‖ ≤ 1) ∧ ∀ x y, x ≠ y → s ≤ dist (E x) (E y)

def DynamicalCode (F : Finset (ZMod n)) (s : ℝ) (d : ℕ) : Prop :=
  ∃ E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d),
    (∀ x, ‖E x‖ ≤ 1) ∧ (∀ x y, x ≠ y → s ≤ dist (E x) (E y)) ∧
      ActualGrid.RightNonexpansive F E

def staticDimension (F : Finset (ZMod n)) (s : ℝ) : ℕ :=
  sInf {d | StaticCode F s d}

def dynamicalDimension (F : Finset (ZMod n)) (s : ℝ) : ℕ :=
  sInf {d | DynamicalCode F s d}

theorem DynamicalCode.static {F : Finset (ZMod n)} {s : ℝ} {d : ℕ}
    (h : DynamicalCode F s d) : StaticCode F s d := by
  obtain ⟨E, hb, hg, _⟩ := h
  exact ⟨E, hb, hg⟩

/-- Projection perpendicular to the all-ones vector makes a simplex of
dimension `Cₙ - 1` with unchanged squared pair distance two. -/
theorem simplex_dynamicalCode (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hsq : s ^ 2 ≤ 2) : DynamicalCode F s (quotientCard F - 1) := by
  classical
  have := actualFinite F hn
  let := Fintype.ofFinite (ActualMinimalSummary F)
  let α := ActualMinimalSummary F
  let V := EuclideanSpace ℝ α
  let ones : V := WithLp.toLp 2 fun _ => 1
  let W : Submodule ℝ V := ℝ ∙ ones
  have hone : ones ≠ 0 := by
    intro h
    have := congrArg (fun v : V => v (actualWord F [])) h
    simp [ones] at this
  have hdim : Module.finrank ℝ Wᗮ = quotientCard F - 1 := by
    have h := W.finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ W = 1 from finrank_span_singleton hone,
      finrank_euclideanSpace, ← Nat.card_eq_fintype_card] at h
    change 1 + Module.finrank ℝ Wᗮ = quotientCard F at h
    omega
  let I := (stdOrthonormalBasis ℝ Wᗮ).repr
  let J := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr hdim)
  let v (x : α) : V := EuclideanSpace.single x 1
  have hv (x : α) : ‖v x‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : α => ℝ) x 1‖ = 1
    rw [PiLp.norm_single]
    norm_num
  have hi (x : α) (y : V) : inner ℝ (v x) y = y x := by
    exact (EuclideanSpace.inner_single_left x (1 : ℝ) y).trans (by simp)
  let E (x : α) := J (I (Wᗮ.orthogonalProjectionOnto (v x)))
  have hd (x y : α) (hxy : x ≠ y) : dist (E x) (E y) = Real.sqrt 2 := by
    have hm : v x - v y ∈ Wᗮ := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [inner_sub_left, hi, hi]
      exact sub_self (1 : ℝ)
    have he : ‖v x - v y‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hv, hv, hi]
      have hz : v y x = 0 := by
        change (PiLp.single 2 (β := fun _ : α => ℝ) y 1) x = 0
        simp [hxy]
      rw [hz]
      norm_num
    dsimp only [E]
    rw [J.dist_map, I.dist_map, dist_eq_norm, ← map_sub,
      Wᗮ.norm_orthogonalProjectionOnto_apply hm, ← he, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x
    dsimp only [E]
    rw [J.norm_map, I.norm_map]
    exact (Wᗮ.norm_orthogonalProjectionOnto_apply_le (v x)).trans_eq (hv x)
  · intro x y h
    rw [hd x y h]
    exact Real.le_sqrt_of_sq_le hsq
  · intro u v a
    by_cases h : actualWord F u = actualWord F v
    · have he := congrArg (fun x => rightWord (by omega : 2 ≤ n) x [a]) h
      simp only [rightWord_actualWord] at he
      rw [he, h, dist_self, dist_self]
    · rw [hd _ _ h]
      by_cases h' : actualWord F (u ++ [a]) = actualWord F (v ++ [a])
      · rw [h', dist_self]
        positivity
      · rw [hd _ _ h']

theorem dynamicalDimension_attained (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hsq : s ^ 2 ≤ 2) : DynamicalCode F s (dynamicalDimension F s) :=
  Nat.sInf_mem (s := {d | DynamicalCode F s d}) ⟨_, simplex_dynamicalCode F hn s hsq⟩

theorem staticDimension_attained (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hsq : s ^ 2 ≤ 2) : StaticCode F s (staticDimension F s) :=
  Nat.sInf_mem (s := {d | StaticCode F s d}) ⟨_, (simplex_dynamicalCode F hn s hsq).static⟩

theorem dynamicalDimension_le_simplex (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hsq : s ^ 2 ≤ 2) : dynamicalDimension F s ≤ quotientCard F - 1 :=
  Nat.sInf_le (simplex_dynamicalCode F hn s hsq)

theorem dynamicalDimension_le_rank_budget (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    dynamicalDimension F s ≤ min (quotientCard F - 1) (embeddingDimension n s) :=
  le_min (dynamicalDimension_le_simplex F hn s hsq.le)
    (Nat.sInf_le (exists_actual_rank_budget F hn s hs hsq))

def staticBudget (n : ℕ) (s : ℝ) : ℕ :=
  1 + ⌈8 * ((bitBudget n : ℝ) + 1) / (defect s) ^ 2⌉₊

theorem staticDimension_le_label_budget (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) : staticDimension F s ≤ staticBudget n s := by
  classical
  have := actualFinite F hn
  let := Fintype.ofFinite (ActualMinimalSummary F)
  have hc : Fintype.card (ActualMinimalSummary F) ≤ 2 ^ bitBudget n := by
    rw [← Nat.card_eq_fintype_card]
    exact quotientCard_le_bitBudget F hn
  have hq : 0 < defect s := by unfold defect; linarith
  have hq1 : defect s < 1 := by unfold defect; nlinarith
  obtain ⟨E, hE⟩ := NearOrthogonalCode.exists_near_orthogonal_label_code_of_card_le
    (bitBudget n) hc (defect s) hq hq1
  rw [show staticBudget n s = NearOrthogonalCode.columnCount (bitBudget n) (defect s) + 1 by
    simp [staticBudget, NearOrthogonalCode.columnCount, Nat.add_comm]]
  apply Nat.sInf_le
  refine ⟨E, ?_, ?_⟩
  · intro x
    have := hE.unit_norm_sq x
    nlinarith [norm_nonneg (E x)]
  · intro x y hxy
    rw [dist_eq_norm]
    apply (sq_le_sq₀ hs.le (norm_nonneg _)).mp
    rw [norm_sub_sq_real, hE.unit_norm_sq, hE.unit_norm_sq]
    have hi := hE.inner_le hxy
    change inner ℝ (E x) (E y) ≤ 1 - s ^ 2 / 2 at hi
    calc
      s ^ 2 = 1 - 2 * (1 - s ^ 2 / 2) + 1 := by ring
      _ ≤ _ := by gcongr

theorem staticDimension_lower_bound (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) :
    ⌈Real.log (quotientCard F : ℝ) / Real.log (1 + 2 / s)⌉₊ ≤ staticDimension F s := by
  have hcnt := factorial_le_quotientCard F hn
  obtain ⟨hN, hfin⟩ := Nat.card_pos_iff.mp ((Nat.factorial_pos n).trans_le hcnt)
  let _ : Nonempty (ActualMinimalSummary F) := hN
  let _ : Finite (ActualMinimalSummary F) := hfin
  let _ : Fintype (ActualMinimalSummary F) := Fintype.ofFinite _
  obtain ⟨E, hb, hg⟩ := staticDimension_attained F hn s hsq
  simpa only [quotientCard, Nat.card_eq_fintype_card, finrank_euclideanSpace, Fintype.card_fin]
    using FiniteEuclideanPacking.ceil_log_card_le_of_family E hs hb hg

theorem dynamicalDimension_exponential_lower (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) :
    2 ^ ⌈3 * ((n / 4 : ℕ) : ℝ) * s ^ 2 / 8⌉₊ ≤ dynamicalDimension F s := by
  obtain ⟨E, hb, hg, he⟩ := dynamicalDimension_attained F (by omega) s hsq
  have h := DynamicalLowerBound.actual_exponential_dimension F hn s hs E he hb hg
  rw [Fintype.card_fin, pow_succ] at h
  have : 0 < (2 : ℕ) ^ ⌈3 * ((n / 4 : ℕ) : ℝ) * s ^ 2 / 8⌉₊ := by positivity
  omega

theorem dynamicalDimension_near_critical (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2) (hq : defect s < 1 / 2) :
    (quotientCard F : ℝ) / (2 + defect s * ((quotientCard F : ℝ) - 2)) ≤
      (dynamicalDimension F s : ℝ) := by
  classical
  have := actualFinite F hn
  let := Fintype.ofFinite (ActualMinimalSummary F)
  have hcard : 2 ≤ Fintype.card (ActualMinimalSummary F) := by
    rw [← Nat.card_eq_fintype_card]
    exact (show 2 ≤ n.factorial from
      (show 2 ≤ (3 : ℕ).factorial by decide).trans (Nat.factorial_le hn)).trans
      (factorial_le_quotientCard F hn)
  obtain ⟨E, hb, hg, _⟩ := dynamicalDimension_attained F hn s hsq
  let X : Matrix (ActualMinimalSummary F) (Fin (dynamicalDimension F s)) ℝ :=
    fun x j => E x j
  have hunit (x : ActualMinimalSummary F) : (∑ k, (X x k) ^ 2) ≤ 1 := by
    change (∑ k, (E x k) ^ 2) ≤ 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    nlinarith [hb x, norm_nonneg (E x)]
  have hgap (x y : ActualMinimalSummary F) (hxy : x ≠ y) :
      2 * (1 - defect s) ≤ ∑ k, (X x k - X y k) ^ 2 := by
    have hd := (sq_le_sq₀ hs.le dist_nonneg).mpr (hg x y hxy)
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq] at hd
    have he : 2 * (1 - defect s) = s ^ 2 := by unfold defect; ring
    simpa [he, X] using hd
  have hq0 : 0 ≤ defect s := by unfold defect; linarith
  simpa only [quotientCard, Nat.card_eq_fintype_card, Fintype.card_fin] using
    NearCriticalSphere.finite_family_dimension_lower_bound_near_critical X
      (defect s) hq0 hq hcard hunit hgap

theorem dynamicalDimension_at_critical (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    (quotientCard F + 1) / 2 ≤ dynamicalDimension F (Real.sqrt 2) ∧
      dynamicalDimension F (Real.sqrt 2) ≤ quotientCard F - 1 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : defect (Real.sqrt 2) = 0 := by simp [defect, hsq]
  have h := dynamicalDimension_near_critical F hn (Real.sqrt 2) (by positivity)
    hsq.le (by rw [hq]; norm_num)
  rw [hq, zero_mul, add_zero] at h
  have h' : quotientCard F ≤ 2 * dynamicalDimension F (Real.sqrt 2) := by
    have := (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp h
    exact_mod_cast (by linarith : (quotientCard F : ℝ) ≤ 2 * dynamicalDimension F (Real.sqrt 2))
  exact ⟨by omega, dynamicalDimension_le_simplex F hn (Real.sqrt 2) hsq.le⟩

private theorem log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)

omit [NeZero n] in
private theorem bitBudget_real_bound (hn : 3 ≤ n) :
    (bitBudget n : ℝ) + 1 ≤ 14 * (n : ℝ) * Real.log n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by linarith)
  have hnlog : 1 ≤ (n : ℝ) * Real.log n := by
    have h := mul_le_mul hnR (log_two_bounds.1.trans hlog) (by norm_num) (by linarith)
    linarith
  let b := Nat.clog 2 n
  have hb : (b : ℝ) + 1 ≤ 6 * Real.log n := by
    have hpow := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < n)
    have hpos : 0 < b := by
      by_contra! hb
      have hb0 : b = 0 := by omega
      have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n
      change n ≤ 2 ^ b at h
      simp [hb0] at h
      omega
    have hreal : (2 : ℝ) ^ (b - 1) < n := by exact_mod_cast hpow
    have h := Real.log_lt_log (by positivity) hreal
    rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h
    have hm := mul_le_mul_of_nonneg_left log_two_bounds.1
      (sub_nonneg.mpr (by exact_mod_cast hpos : (1 : ℝ) ≤ b))
    linarith [log_two_bounds.1]
  have hmul := mul_le_mul (show (n : ℝ) + 1 ≤ 2 * n by linarith) hb
    (by positivity : 0 ≤ (b : ℝ) + 1) (by positivity : 0 ≤ 2 * (n : ℝ))
  simp only [bitBudget, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  change ((n : ℝ) + 1) * ((b : ℝ) + 1) + 1 ≤ _
  linarith only [hmul, hnlog]

private theorem ceil_budget_mul (a q : ℝ) (ha : 0 ≤ a) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 + (⌈a / q ^ 2⌉₊ : ℝ)) * q ^ 2 ≤ a + 2 := by
  have h := Nat.ceil_lt_add_one (div_nonneg ha (sq_nonneg q))
  have hm := mul_lt_mul_of_pos_right h (sq_pos_of_pos hq)
  have hid : a / q ^ 2 * q ^ 2 = a := div_mul_cancel₀ _ (sq_pos_of_pos hq).ne'
  rw [add_mul, hid] at hm
  have hq2 : q ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hq.le zero_le_one).mpr hq1
  linarith only [hm, hq2]

theorem staticDimension_polynomial_bound (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    (staticDimension F s : ℝ) * (defect s) ^ 2 ≤ 128 * (n : ℝ) * Real.log n := by
  have hq : 0 < defect s := by unfold defect; linarith
  have hq1 : defect s ≤ 1 := by unfold defect; nlinarith
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnlog : 1 ≤ (n : ℝ) * Real.log n := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by linarith)
    have h := mul_le_mul hnR (log_two_bounds.1.trans hlog) (by norm_num) (by linarith)
    linarith
  have hd := staticDimension_le_label_budget F hn s hs hsq
  calc
    _ ≤ (staticBudget n s : ℝ) * (defect s) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    _ ≤ 8 * ((bitBudget n : ℝ) + 1) + 2 := by
      simpa only [staticBudget, Nat.cast_add, Nat.cast_one] using
        ceil_budget_mul (8 * ((bitBudget n : ℝ) + 1)) (defect s) (by positivity) hq hq1
    _ ≤ _ := by linarith only [bitBudget_real_bound hn, hnlog]

/-- The finite upper estimate with an absolute constant in the polynomial
prefactor of Theorem 2. -/
theorem dynamicalDimension_polynomial_bound (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    (dynamicalDimension F s : ℝ) * (defect s) ^ 2 ≤
      1024 * (n : ℝ) ^ 4 * Real.log n * 2 ^ n := by
  have hq : 0 < defect s := by unfold defect; linarith
  have hq1 : defect s ≤ 1 := by unfold defect; nlinarith
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 / 2 ≤ Real.log n :=
    log_two_bounds.1.trans (Real.log_le_log (by norm_num) (by linarith))
  have hpoly : 1 ≤ (n : ℝ) ^ 3 * Real.log n := by
    have hp : (27 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hnR 3
      norm_num at h
      exact h
    have h := mul_le_mul hp hlog (by norm_num) (by positivity)
    linarith
  have hbit := mul_le_mul_of_nonneg_left (bitBudget_real_bound hn)
    (by positivity : 0 ≤ 32 * (n : ℝ) ^ 2)
  have hcoef : 32 * (n : ℝ) ^ 2 * ((bitBudget n : ℝ) + 1) + 2 ≤
      512 * (n : ℝ) ^ 3 * Real.log n := by
    linarith only [hbit, hpoly]
  have hpower : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hN : (1 : ℝ) ≤ (n : ℝ) * 2 ^ n := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) hpower
  have hd := (dynamicalDimension_le_rank_budget F hn s hs hsq).trans (min_le_right _ _)
  calc
    _ ≤ (embeddingDimension n s : ℝ) * (defect s) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    _ = (1 + (n : ℝ) * 2 ^ n) *
        ((1 + (⌈32 * (n : ℝ) ^ 2 * (bitBudget n + 1) / (defect s) ^ 2⌉₊ : ℝ)) *
          (defect s) ^ 2) := by simp only [embeddingDimension, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    _ ≤ (2 * ((n : ℝ) * 2 ^ n)) * (512 * (n : ℝ) ^ 3 * Real.log n) :=
      mul_le_mul (by linarith only [hN])
        ((ceil_budget_mul _ _ (by positivity) hq hq1).trans hcoef) (by positivity) (by positivity)
    _ = _ := by ring

private theorem log_quotientCard_lower (F : Finset (ZMod n)) (hn : 8 ≤ n) :
    (n : ℝ) * Real.log n / 4 ≤ Real.log (quotientCard F : ℝ) := by
  let m := n / 2
  have hm : m ≤ n := by dsimp [m]; omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnle : (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have h : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2 * m + 1 by dsimp [m]; omega)
    nlinarith
  have hlog := Real.log_le_log hnR hnle
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hexp : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
    have hh : n ≤ 2 * (n - m) := by dsimp [m]; omega
    have hh' : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast hh
    linarith
  have hpow : (m + 1) ^ (n - m) ≤ quotientCard F := by
    calc
      _ ≤ m.factorial * (m + 1) ^ (n - m) := by
        have h : 1 ≤ m.factorial := Nat.factorial_pos m
        simpa only [one_mul] using Nat.mul_le_mul_right ((m + 1) ^ (n - m)) h
      _ ≤ n.factorial := by simpa only [Nat.add_sub_of_le hm] using
        (Nat.factorial_mul_pow_le_factorial (m := m) (n := n - m))
      _ ≤ _ := factorial_le_quotientCard F (by omega)
  have hpowR : ((m : ℝ) + 1) ^ (n - m) ≤ (quotientCard F : ℝ) := by exact_mod_cast hpow
  have h := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at h
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ = ((n : ℝ) / 2) * (Real.log n / 2) := by ring
    _ ≤ ((n - m : ℕ) : ℝ) * Real.log ((m : ℝ) + 1) :=
      mul_le_mul hexp (by linarith) (by positivity) (by positivity)
    _ ≤ _ := h

/-- The finite witnesses and packing estimate for the static part of
Corollary 2.1. For fixed subcritical `s`, the factors depending on `s`
are constant across the family of rings. -/
theorem fixed_gap_static_bounds (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    (n : ℝ) * Real.log n / (4 * Real.log (1 + 2 / s)) ≤ staticDimension F s ∧
    (staticDimension F s : ℝ) ≤ (128 / (defect s) ^ 2) * n * Real.log n := by
  have hsbase : (1 : ℝ) < 1 + 2 / s := lt_add_of_pos_right _ (by positivity)
  refine ⟨?_, ?_⟩
  · have h := Nat.ceil_le.mp (staticDimension_lower_bound F (by omega) s hs hsq.le)
    calc
      _ = ((n : ℝ) * Real.log n / 4) / Real.log (1 + 2 / s) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right (log_quotientCard_lower F hn)
        (Real.log_pos hsbase).le).trans h
  · have hq : 0 < defect s := by unfold defect; linarith
    calc
      _ ≤ (128 * (n : ℝ) * Real.log n) / (defect s) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hq)).mpr (staticDimension_polynomial_bound F (by omega) s hs hsq)
      _ = _ := by ring

def comparisonCoefficient (s : ℝ) : ℝ := 3 * s ^ 2 * Real.log 2 / 64

private theorem log_dynamicalDimension_lower (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s₀ s : ℝ) (hs₀ : 0 < s₀) (hss : s₀ ≤ s) (hsq : s ^ 2 ≤ 2) :
    0 < dynamicalDimension F s ∧
      comparisonCoefficient s₀ * n ≤ Real.log (dynamicalDimension F s : ℝ) := by
  let t := ⌈3 * ((n / 4 : ℕ) : ℝ) * s ^ 2 / 8⌉₊
  have h := dynamicalDimension_exponential_lower F hn s (hs₀.trans_le hss) hsq
  have hd : 0 < dynamicalDimension F s := (by positivity : 0 < (2 : ℕ) ^ t).trans_le h
  have hp : (2 : ℝ) ^ t ≤ (dynamicalDimension F s : ℝ) := by
    have hh : ((2 ^ t : ℕ) : ℝ) ≤ (dynamicalDimension F s : ℝ) := Nat.cast_le.mpr h
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  refine ⟨hd, le_trans ?_ hl⟩
  have hn4 : (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
    have h : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 8 * (n / 4) by omega)
    linarith
  have hs2 := (sq_le_sq₀ hs₀.le (hs₀.trans_le hss).le).mpr hss
  have ht : (3 * ((n / 4 : ℕ) : ℝ) * s ^ 2 / 8) ≤ t := Nat.le_ceil _
  have hm := mul_le_mul hn4 hs2 (sq_nonneg s₀) (Nat.cast_nonneg _)
  have hscale : comparisonCoefficient s₀ * n ≤ (t : ℝ) * Real.log 2 := by
    unfold comparisonCoefficient
    calc
      _ = (3 * ((n : ℝ) / 8 * s₀ ^ 2) / 8) * Real.log 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
        linarith only [hm, ht]
  exact hscale

private theorem log_dynamicalDimension_upper (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    Real.log (dynamicalDimension F s : ℝ) ≤
      16 * (n : ℝ) + 2 * Real.log (defect s)⁻¹ := by
  have hq : 0 < defect s := by unfold defect; linarith
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hd : (0 : ℝ) < dynamicalDimension F s := by
    exact_mod_cast (log_dynamicalDimension_lower F hn s s hs le_rfl hsq.le).1
  have h := dynamicalDimension_polynomial_bound F (by omega) s hs hsq
  have hp : (dynamicalDimension F s : ℝ) ≤
      ((2 : ℝ) ^ 10 * (n : ℝ) ^ 5 * 2 ^ n) / (defect s) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
    refine h.trans ?_
    calc
      _ ≤ 1024 * (n : ℝ) ^ 4 * (n : ℝ) * 2 ^ n := by
        gcongr
        exact (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
      _ = _ := by ring
  have hlog := Real.log_le_log hd hp
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  norm_num at hlog
  rw [Real.log_inv]
  have hl := Real.log_le_sub_one_of_pos hnpos
  have hm := mul_le_mul_of_nonneg_left log_two_bounds.2 (by positivity : (0 : ℝ) ≤ n)
  linarith only [hlog, hl, hm, hnR, log_two_bounds.2]

private theorem log_quotient_le_log_three_add
    (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2)
    (hq : defect s < 1 / 2) (hcase : defect s * (quotientCard F : ℝ) ≤ 1) :
    Real.log (quotientCard F : ℝ) ≤ Real.log (dynamicalDimension F s : ℝ) + Real.log 3 := by
  have hq0 : 0 ≤ defect s := by unfold defect; linarith
  have hC : 2 ≤ (quotientCard F : ℝ) := by
    exact_mod_cast (show 2 ≤ quotientCard F from
      (show 2 ≤ (3 : ℕ).factorial by decide).trans
        ((Nat.factorial_le (by omega : 3 ≤ n)).trans (factorial_le_quotientCard F (by omega))))
  have hden : 0 < 2 + defect s * ((quotientCard F : ℝ) - 2) :=
    lt_add_of_pos_of_le (by norm_num) (mul_nonneg hq0 (sub_nonneg.mpr hC))
  have hden' : 2 + defect s * ((quotientCard F : ℝ) - 2) ≤ 3 := by
    linarith only [hcase, hq0]
  have h := (div_le_iff₀ hden).mp (dynamicalDimension_near_critical F (by omega) s hs hsq hq)
  have hd : (0 : ℝ) < dynamicalDimension F s := by
    exact_mod_cast (log_dynamicalDimension_lower F hn s s hs le_rfl hsq).1
  have hc := h.trans (mul_le_mul_of_nonneg_left hden' hd.le)
  have hl := Real.log_le_log (show (0 : ℝ) < quotientCard F by linarith) hc
  rwa [Real.log_mul hd.ne' (by norm_num)] at hl

private theorem log_inverse_le_log_three_add
    (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 ≤ 2)
    (hq : defect s < 1 / 2) (hqpos : 0 < defect s)
    (hcase : 1 ≤ defect s * (quotientCard F : ℝ)) :
    Real.log (defect s)⁻¹ ≤ Real.log (dynamicalDimension F s : ℝ) + Real.log 3 := by
  have hC : (0 : ℝ) < quotientCard F := by
    exact_mod_cast (Nat.factorial_pos n).trans_le (factorial_le_quotientCard F (by omega))
  have hC2 : (2 : ℝ) ≤ quotientCard F := by
    have h : (2 : ℝ) * 1 ≤ 2 * (defect s * (quotientCard F : ℝ)) :=
      mul_le_mul_of_nonneg_left hcase (by norm_num)
    have h' : 2 * (defect s * (quotientCard F : ℝ)) ≤ (quotientCard F : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hq.le hC.le]
    linarith only [h, h']
  have hden : 0 < 2 + defect s * ((quotientCard F : ℝ) - 2) :=
    lt_add_of_pos_of_le (by norm_num) (mul_nonneg hqpos.le (sub_nonneg.mpr hC2))
  have hden' : 2 + defect s * ((quotientCard F : ℝ) - 2) ≤ 3 * (defect s * (quotientCard F : ℝ)) := by
    linarith only [hcase, hqpos]
  have h := (div_le_iff₀ hden).mp (dynamicalDimension_near_critical F (by omega) s hs hsq hq)
  have hd : (0 : ℝ) < dynamicalDimension F s := by
    exact_mod_cast (log_dynamicalDimension_lower F hn s s hs le_rfl hsq).1
  have hc := h.trans (mul_le_mul_of_nonneg_left hden' hd.le)
  have hc' : (defect s)⁻¹ ≤ (dynamicalDimension F s : ℝ) * 3 := by
    apply (inv_le_iff_one_le_mul₀ hqpos).2
    have hh : (quotientCard F : ℝ) ≤
        ((dynamicalDimension F s : ℝ) * 3 * defect s) * (quotientCard F : ℝ) := by
      calc
        _ ≤ (dynamicalDimension F s : ℝ) * (3 * (defect s * (quotientCard F : ℝ))) := hc
        _ = _ := by ring
    exact (le_mul_iff_one_le_left hC).mp hh
  have hl := Real.log_le_log (inv_pos.mpr hqpos) hc'
  rwa [Real.log_mul hd.ne' (by norm_num)] at hl

/-- The crossover scale with the critical endpoint evaluated as `log Cₙ`. -/
def logarithmicScale (F : Finset (ZMod n)) (s : ℝ) : ℝ :=
  if defect s = 0 then Real.log (quotientCard F)
  else min (Real.log (quotientCard F)) ((n : ℝ) + Real.log (defect s)⁻¹)

/-- Uniform constants for the logarithmic scale in Theorem 2, including
the critical endpoint. The coefficient on the lower side depends only on
the specified positive lower gap `s₀`. -/
theorem dynamicalDimension_logarithmic_scale (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s₀ s : ℝ) (hs₀ : 0 < s₀) (hss : s₀ ≤ s) (hsq : s ^ 2 ≤ 2) :
    logarithmicScale F s / (1 + (1 + Real.log 3) / comparisonCoefficient s₀) ≤
      Real.log (dynamicalDimension F s : ℝ) ∧
    Real.log (dynamicalDimension F s : ℝ) ≤ 16 * logarithmicScale F s := by
  let a := comparisonCoefficient s₀
  let L := Real.log (dynamicalDimension F s : ℝ)
  let C := Real.log (quotientCard F : ℝ)
  let R := Real.log (defect s)⁻¹
  have ha : 0 < a := by unfold a comparisonCoefficient; positivity
  have hs := hs₀.trans_le hss
  have ⟨hd, hl⟩ := log_dynamicalDimension_lower F hn s₀ s hs₀ hss hsq
  change a * (n : ℝ) ≤ L at hl
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 0 < L := (mul_pos ha (by linarith)).trans_le hl
  have hln : (n : ℝ) ≤ L / a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hl)
  have h1 : 1 ≤ L / a := hnR.trans hln
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog3' := mul_le_mul_of_nonneg_left h1 hlog3
  have hC : L ≤ C := by
    apply Real.log_le_log (by exact_mod_cast hd)
    exact_mod_cast (dynamicalDimension_le_simplex F (by omega) s hsq).trans (Nat.sub_le _ _)
  have hq0 : 0 ≤ defect s := by unfold defect; linarith
  have hq1 : defect s ≤ 1 := by unfold defect; nlinarith
  have hden : 0 < 1 + (1 + Real.log 3) / a := by positivity
  change logarithmicScale F s / (1 + (1 + Real.log 3) / a) ≤ L ∧ L ≤ _
  refine ⟨(div_le_iff₀ hden).mpr ?_, ?_⟩
  · have hbudget : L * (1 + (1 + Real.log 3) / a) =
        L + L / a + Real.log 3 * (L / a) := by ring
    rw [hbudget]
    by_cases hzero : defect s = 0
    · rw [logarithmicScale, if_pos hzero]
      have h := log_quotient_le_log_three_add F hn s hs hsq
        (by rw [hzero]; norm_num) (by rw [hzero]; norm_num)
      change C ≤ L + Real.log 3 at h
      linarith only [h, h1, hlog3']
    rw [logarithmicScale, if_neg hzero]
    have hqpos := lt_of_le_of_ne hq0 (Ne.symm hzero)
    by_cases hq : defect s < 1 / 2
    · by_cases hc : defect s * (quotientCard F : ℝ) ≤ 1
      · apply (min_le_left _ _).trans
        have h := log_quotient_le_log_three_add F hn s hs hsq hq hc
        linarith only [h, h1, hlog3']
      · apply (min_le_right _ _).trans
        have h := log_inverse_le_log_three_add F hn s hs hsq hq hqpos (le_of_not_ge hc)
        linarith only [h, hln, hlog3']
    · apply (min_le_right _ _).trans
      have hinv : (defect s)⁻¹ ≤ 3 :=
        (inv_le_iff_one_le_mul₀ hqpos).2 (by linarith only [le_of_not_gt hq])
      have h := Real.log_le_log (inv_pos.mpr hqpos) hinv
      linarith only [h, hln, hlog3', hL]
  · by_cases hzero : defect s = 0
    · rw [logarithmicScale, if_pos hzero]
      linarith only [hC, hL]
    rw [logarithmicScale, if_neg hzero, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
    have hqpos := lt_of_le_of_ne hq0 (Ne.symm hzero)
    have hsq' : s ^ 2 < 2 := by unfold defect at hqpos; linarith
    have hR : 0 ≤ R := Real.log_nonneg ((one_le_inv₀ hqpos).mpr hq1)
    have hu := log_dynamicalDimension_upper F hn s hs hsq'
    exact le_min (by linarith only [hC, hL]) (by linarith only [hu, hR])

/-- The dynamical part of Corollary 2.1 with gap-dependent constants. -/
theorem fixed_gap_dynamical_bounds (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    comparisonCoefficient s * n ≤ Real.log (dynamicalDimension F s : ℝ) ∧
    Real.log (dynamicalDimension F s : ℝ) ≤ (16 + 2 * Real.log (defect s)⁻¹) * n := by
  have hq : 0 < defect s := by unfold defect; linarith
  have hq1 : defect s ≤ 1 := by unfold defect; nlinarith
  have hR : 0 ≤ Real.log (defect s)⁻¹ := Real.log_nonneg ((one_le_inv₀ hq).mpr hq1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨(log_dynamicalDimension_lower F hn s s hs le_rfl hsq.le).2, ?_⟩
  have h := mul_le_mul_of_nonneg_right hnR (show 0 ≤ 2 * Real.log (defect s)⁻¹ by positivity)
  linarith only [h, log_dynamicalDimension_upper F hn s hs hsq]

#print axioms dynamicalDimension_attained
#print axioms dynamicalDimension_le_rank_budget
#print axioms dynamicalDimension_polynomial_bound
#print axioms dynamicalDimension_at_critical
#print axioms dynamicalDimension_logarithmic_scale
#print axioms fixed_gap_static_bounds
#print axioms fixed_gap_dynamical_bounds

end

end WitnessGeometry.DynamicalDimensionScale
