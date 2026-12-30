import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Paper XXVI v2.0: distance-layer envelope algebra

Section 6 of Paper XXVI v2.0. The extremal distance-reset chain of depth
`D` on an alphabet of size `k` has means
`m_j = (k^(D+1) - k^(D-j+1)) / (k - 1)` and Perron root determined by
`(k - 1) Σ_{j=1}^D x^(-j) = 1`.

This module checks the closed mean formula, the comparison-vector
recurrence, uniqueness of the positive Perron root, and strict increase of
that root in the depth. It also records the survival word-count recurrence
of the extremal distance process. Pair-chain comparison remains a manuscript
argument.
-/

namespace Rime.Paper26

open scoped BigOperators

noncomputable def distanceEnvelope (k D : ℕ) : ℝ :=
  ((k : ℝ) ^ (D + 1) - k) / ((k : ℝ) - 1)

noncomputable def distanceMean (k D j : ℕ) : ℝ :=
  ((k : ℝ) ^ (D + 1) - (k : ℝ) ^ (D - j + 1)) / ((k : ℝ) - 1)

noncomputable def distanceRecip (k D : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 D, (x⁻¹) ^ j

noncomputable def distancePoly (k D : ℕ) (x : ℝ) : ℝ :=
  x ^ D - ((k : ℝ) - 1) * ∑ j ∈ Finset.range D, x ^ j

noncomputable def distanceWeight (k j : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 j, (x⁻¹) ^ ℓ

/-- Surviving words of the extremal distance process. From distance `j ≥ 1`,
one letter decreases the distance by one and the other `k - 1` letters reset
the distance to `D`. Distance `0` is absorbing. -/
def survivalCount (k D : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 0 else 1
  | t + 1, j =>
      if j = 0 then 0
      else survivalCount k D t (j - 1) + (k - 1) * survivalCount k D t D

theorem survivalCount_zero_absorbed (k D : ℕ) : survivalCount k D 0 0 = 0 := by
  simp [survivalCount]

theorem survivalCount_zero_live (k D j : ℕ) (hj : 1 ≤ j) :
    survivalCount k D 0 j = 1 := by
  simp [survivalCount, show j ≠ 0 by omega]

theorem survivalCount_absorbed (k D t : ℕ) : survivalCount k D t 0 = 0 := by
  cases t <;> simp [survivalCount]

theorem survivalCount_succ (k D t j : ℕ) (hj : 1 ≤ j) :
    survivalCount k D (t + 1) j =
      survivalCount k D t (j - 1) + (k - 1) * survivalCount k D t D := by
  simp [survivalCount, show j ≠ 0 by omega]

theorem survivalCount_mono {k D : ℕ} (t : ℕ) :
    ∀ j j', j ≤ j' → survivalCount k D t j ≤ survivalCount k D t j' := by
  induction t with
  | zero =>
      intro j j' hjj
      by_cases hj : j = 0
      · simp [survivalCount, hj]
      · have hj' : j' ≠ 0 := by omega
        simp [survivalCount, hj, hj']
  | succ t ih =>
      intro j j' hjj
      by_cases hj : j = 0
      · simp [survivalCount, hj]
      · have hj' : j' ≠ 0 := by omega
        have hpred : j - 1 ≤ j' - 1 := Nat.sub_le_sub_right hjj 1
        simp only [survivalCount, hj, hj', ↓reduceIte]
        exact Nat.add_le_add (ih _ _ hpred) le_rfl

theorem survivalCount_le_depth {k D t j : ℕ} (hj : j ≤ D) :
    survivalCount k D t j ≤ survivalCount k D t D :=
  survivalCount_mono t j D hj

theorem distanceMean_zero (k D : ℕ) : distanceMean k D 0 = 0 := by
  simp [distanceMean]

theorem distanceMean_depth (k D : ℕ) :
    distanceMean k D D = distanceEnvelope k D := by
  simp [distanceMean, distanceEnvelope]

theorem distanceEnvelope_pos {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) :
    0 < distanceEnvelope k D := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hpow : (k : ℝ) ^ 1 < (k : ℝ) ^ (D + 1) :=
    pow_lt_pow_right₀ hk1 (by omega)
  have : (k : ℝ) < (k : ℝ) ^ (D + 1) := by simpa using hpow
  exact div_pos (sub_pos.mpr this) (sub_pos.mpr hk1)

theorem distanceMean_strictMono {k D j : ℕ} (hk : 2 ≤ k) (hj : j < D) :
    distanceMean k D j < distanceMean k D (j + 1) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hden : 0 < (k : ℝ) - 1 := sub_pos.mpr hk1
  have hexp : D - (j + 1) + 1 < D - j + 1 := by omega
  have hpow : (k : ℝ) ^ (D - (j + 1) + 1) < (k : ℝ) ^ (D - j + 1) :=
    pow_lt_pow_right₀ hk1 hexp
  unfold distanceMean
  gcongr

theorem distanceMean_recurrence {k D j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjD : j ≤ D) :
    distanceMean k D j =
      1 + distanceMean k D (j - 1) / k + ((k : ℝ) - 1) * distanceMean k D D / k := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hpred : D - (j - 1) + 1 = (D - j + 1) + 1 := by omega
  have hdepth : D - D + 1 = 1 := by omega
  unfold distanceMean
  field_simp [hk0, hk1]
  rw [hpred, pow_succ, hdepth, pow_one]
  ring

theorem distanceWeight_zero (k : ℕ) (x : ℝ) : distanceWeight k 0 x = 0 := by
  simp [distanceWeight]

theorem distanceWeight_recurrence {k j : ℕ} {x : ℝ} (hx : x ≠ 0) (hj : 1 ≤ j) :
    distanceWeight k j x = (distanceWeight k (j - 1) x + ((k : ℝ) - 1)) / x := by
  have hI : Finset.Icc 1 j = insert 1 ((Finset.Icc 1 (j - 1)).image Nat.succ) := by
    ext t
    constructor
    · intro ht
      have ht' := Finset.mem_Icc.mp ht
      by_cases h1 : t = 1
      · simp [h1]
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        refine Finset.mem_image.mpr ⟨t - 1, ?_, ?_⟩
        · simp [Finset.mem_Icc]; omega
        · omega
    · intro ht
      rcases Finset.mem_insert.mp ht with h1 | hrest
      · simp [h1, Finset.mem_Icc]; omega
      · rcases Finset.mem_image.mp hrest with ⟨u, hu, rfl⟩
        have hu' := Finset.mem_Icc.mp hu
        simp [Finset.mem_Icc]; omega
  have hnot : 1 ∉ (Finset.Icc 1 (j - 1)).image Nat.succ := by
    intro h
    rcases Finset.mem_image.mp h with ⟨u, hu, hsucc⟩
    have hu' := Finset.mem_Icc.mp hu
    omega
  unfold distanceWeight
  rw [hI, Finset.sum_insert hnot, Finset.sum_image]
  · have hpow : ∀ ℓ ∈ Finset.Icc 1 (j - 1), (x⁻¹) ^ ℓ.succ = x⁻¹ * (x⁻¹) ^ ℓ := by
      intro ℓ _; rw [pow_succ']
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
    field_simp [hx]
    ring
  · intro a ha b hb h
    exact Nat.succ.inj h

theorem distanceRecip_eq_weight (k D : ℕ) (x : ℝ) :
    distanceRecip k D x = distanceWeight k D x := rfl

theorem distanceRecip_strictAnti {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    distanceRecip k D y < distanceRecip k D x := by
  have hy : 0 < y := lt_trans hx hxy
  have hfac : 0 < (k : ℝ) - 1 := by
    have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    linarith
  have hsum :
      ∑ j ∈ Finset.Icc 1 D, (y⁻¹) ^ j < ∑ j ∈ Finset.Icc 1 D, (x⁻¹) ^ j := by
    refine Finset.sum_lt_sum ?le ?lt
    · intro j hj
      exact pow_le_pow_left₀ (inv_nonneg.mpr hy.le) (inv_anti₀ hx hxy.le) _
    · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩, ?_⟩
      simpa using (inv_strictAnti₀ hx hxy)
  exact mul_lt_mul_of_pos_left hsum hfac

theorem distancePoly_eq_recip {k D : ℕ} {x : ℝ} (hx : x ≠ 0) :
    distancePoly k D x = x ^ D * (1 - distanceRecip k D x) := by
  have hreindex :
      ∑ j ∈ Finset.range D, x ^ j =
        ∑ j ∈ Finset.Icc 1 D, x ^ (D - j) := by
    refine Finset.sum_bij (fun j _ => D - j) ?_ ?_ ?_ ?_
    · intro j hj
      have : j < D := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      have ha' : a < D := Finset.mem_range.mp ha
      have hb' : b < D := Finset.mem_range.mp hb
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨D - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have : D - (D - j) = j := by
        have : j < D := Finset.mem_range.mp hj
        omega
      rw [this]
  have hterm : ∀ j ∈ Finset.Icc 1 D, x ^ (D - j) = x ^ D * (x⁻¹) ^ j := by
    intro j hj
    have hjD : j ≤ D := (Finset.mem_Icc.mp hj).2
    have hmul : x ^ (D - j) * x ^ j = x ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hjD]
    have hxj : x ^ j ≠ 0 := pow_ne_zero _ hx
    calc
      x ^ (D - j) = x ^ (D - j) * (x ^ j * (x ^ j)⁻¹) := by
        rw [mul_inv_cancel₀ hxj, mul_one]
      _ = x ^ D * (x ^ j)⁻¹ := by rw [← mul_assoc, hmul]
      _ = x ^ D * (x⁻¹) ^ j := by rw [inv_pow]
  unfold distancePoly distanceRecip
  rw [hreindex, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

theorem distanceRoot_unique {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hxR : distanceRecip k D x = 1) (hyR : distanceRecip k D y = 1) :
    x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := distanceRecip_strictAnti hk hD hx h
    linarith
  · exact h
  · have := distanceRecip_strictAnti hk hD hy h
    linarith

theorem distanceRecip_one (k D : ℕ) :
    distanceRecip k D 1 = ((k : ℝ) - 1) * D := by
  simp [distanceRecip]

theorem geom_inv_sum {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∑ j ∈ Finset.Icc 1 D, ((k : ℝ)⁻¹) ^ j =
      (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹ ^ D) / (1 - (k : ℝ)⁻¹) := by
  have hk1 : (k : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  induction D with
  | zero => cases hD
  | succ D ih =>
    by_cases hD0 : D = 0
    · subst hD0
      simp [Finset.Icc_self]
      field_simp [hk1]
    · have hDpos : 1 ≤ D := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hD0)
      have hsplit : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
        ext t; simp [Finset.mem_Icc]; omega
      have hnot : D + 1 ∉ Finset.Icc 1 D := by simp [Finset.mem_Icc]
      rw [hsplit, Finset.sum_insert hnot, ih hDpos, pow_succ]
      field_simp [hk1]
      ring

theorem distanceRecip_alphabet {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) :
    distanceRecip k D k < 1 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hden : 0 < 1 - (k : ℝ)⁻¹ := sub_pos.mpr hratio
  have hpow : 0 < ((k : ℝ)⁻¹) ^ D := pow_pos (inv_pos.mpr (by linarith)) _
  have hsum := geom_inv_sum hk hD
  have hlt :
      ∑ j ∈ Finset.Icc 1 D, ((k : ℝ)⁻¹) ^ j <
        (k : ℝ)⁻¹ / (1 - (k : ℝ)⁻¹) := by
    rw [hsum]
    have hnum : (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹ ^ D) < (k : ℝ)⁻¹ := by
      nlinarith [inv_pos.mpr (show (0 : ℝ) < k by linarith)]
    exact div_lt_div_of_pos_right hnum hden
  have htail : (k : ℝ)⁻¹ / (1 - (k : ℝ)⁻¹) = 1 / ((k : ℝ) - 1) := by
    field_simp
  have hfac : 0 < (k : ℝ) - 1 := by linarith
  unfold distanceRecip
  have := mul_lt_mul_of_pos_left (hlt.trans_eq htail) hfac
  have hcancel : ((k : ℝ) - 1) * (1 / ((k : ℝ) - 1)) = 1 := by
    field_simp
  linarith

theorem distanceRecip_continuousOn {k D : ℕ} :
    ContinuousOn (distanceRecip k D) (Set.Ioi (0 : ℝ)) := by
  unfold distanceRecip
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ ?_
  intro j hj
  exact (continuousOn_inv₀.mono (by intro x hx; exact ne_of_gt hx)).pow _

theorem distanceRoot_exists {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∃ x, 0 < x ∧ x ≤ (k : ℝ) ∧ distanceRecip k D x = 1 ∧
      ∀ y, 0 < y → distanceRecip k D y = 1 → y = x := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  by_cases hbase : k = 2 ∧ D = 1
  · have hk2 : k = 2 := hbase.1
    have hD1 : D = 1 := hbase.2
    have h1 : distanceRecip k D 1 = 1 := by
      simp [distanceRecip, hk2, hD1, Finset.Icc_self]
      norm_num
    refine ⟨1, by norm_num, ?_, h1, ?_⟩
    · norm_num [hk2]
    · intro y hy hyR
      exact distanceRoot_unique hk hD hy (by norm_num) hyR h1
  · have hleft : 1 < distanceRecip k D 1 := by
      rw [distanceRecip_one]
      have : (1 : ℝ) < ((k : ℝ) - 1) * D := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
        by_cases hkEq : k = 2
        · have hD2 : 2 ≤ D := by
            have : D ≠ 1 := fun h => hbase ⟨hkEq, h⟩
            omega
          have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
          nlinarith
        · have : (3 : ℝ) ≤ k := by
            have : 3 ≤ k := by omega
            exact_mod_cast this
          nlinarith
      exact this
    have hright : distanceRecip k D (k : ℝ) < 1 := distanceRecip_alphabet hk hD
    have hsub : Set.Icc (1 : ℝ) k ⊆ Set.Ioi 0 := by
      intro x hx
      exact lt_of_lt_of_le (by norm_num) hx.1
    have hcont : ContinuousOn (distanceRecip k D) (Set.Icc (1 : ℝ) k) :=
      (distanceRecip_continuousOn (k := k) (D := D)).mono hsub
    obtain ⟨x, hx, hxz⟩ :=
      intermediate_value_Icc' hkR hcont ⟨hright.le, hleft.le⟩
    refine ⟨x, lt_of_lt_of_le (by norm_num) hx.1, hx.2, hxz, ?_⟩
    intro y hy hyR
    exact distanceRoot_unique hk hD hy (lt_of_lt_of_le (by norm_num) hx.1) hyR hxz

theorem distanceRoot_strictMono_depth {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxR : distanceRecip k D x = 1) (hyR : distanceRecip k (D + 1) y = 1) :
    x < y := by
  have hsplit :
      distanceRecip k (D + 1) x =
        1 + ((k : ℝ) - 1) * (x⁻¹) ^ (D + 1) := by
    unfold distanceRecip at hxR ⊢
    have hsplit : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext t; simp [Finset.mem_Icc]; omega
    have hnot : D + 1 ∉ Finset.Icc 1 D := by simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnot, mul_add, hxR, add_comm]
  have hfac : 0 < (k : ℝ) - 1 := by
    have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    linarith
  have hgt : 1 < distanceRecip k (D + 1) x := by
    rw [hsplit]
    have : 0 < ((k : ℝ) - 1) * (x⁻¹) ^ (D + 1) :=
      mul_pos hfac (pow_pos (inv_pos.mpr hx) _)
    linarith
  have hnot : ¬ y ≤ x := by
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := distanceRecip_strictAnti hk (show 1 ≤ D + 1 by omega) hy hlt
      linarith
    · rw [heq] at hyR
      linarith
  exact lt_of_not_ge hnot

end Rime.Paper26
