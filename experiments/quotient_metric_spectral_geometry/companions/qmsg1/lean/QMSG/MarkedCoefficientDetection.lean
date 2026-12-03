import QMSG.KernelMomentMatching
import QMSG.SharpFibreSeparation

namespace QMSG.MarkedWalk

open GeneratingAlphabet
open scoped BigOperators Matrix

attribute [local instance] Classical.decEq

variable {A G H : Type*} [Fintype A] [Group G] [Group H] [Fintype G] [Fintype H]

/-- At order zero this is the complementary projection, not the identity. -/
noncomputable def maskedWalkPower (label : A → G) (q : G →* H) (L : ℕ) : Matrix G G ℝ :=
  walkOperator label ^ L * (1 - fibreAverage q)

theorem walkOperator_mul_fibreAverage_apply (label : A → G) (q : G →* H)
    (L : ℕ) (x u : G) :
    (walkOperator label ^ L * fibreAverage q) x u =
      (count (q ∘ label) L (q x) (q u) : ℝ) /
        ((Fintype.card A : ℝ) ^ L * (kernelSize q : ℝ)) := by
  have hp := count_pushforward label q L x (q u)
  have hreal : (∑ z : G, if q z = q u then (count label L x z : ℝ) else 0) =
      (count (q ∘ label) L (q x) (q u) : ℝ) := by
    exact_mod_cast hp
  rw [Matrix.mul_apply]
  simp only [walkOperator_pow_apply, fibreAverage_apply]
  calc
    _ = ∑ z : G, (if q z = q u then (count label L x z : ℝ) else 0) /
        ((Fintype.card A : ℝ) ^ L * (kernelSize q : ℝ)) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : q z = q u
      · simp only [hz, if_true, div_eq_mul_inv, mul_inv_rev]
        ring
      · simp [hz]
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, hreal]

/-- Compare the quotient matrix entry with the masked entry at one marked lift. -/
noncomputable def liftCoefficientGap (label : A → G) (q : G →* H) (L : ℕ) (u : G) : ℝ :=
  (walkOperator (q ∘ label) ^ L) 1 (q u) -
    ((kernelSize q : ℝ) / ((kernelSize q : ℝ) - 1)) * maskedWalkPower label q L 1 u

private theorem liftCoefficientGap_eq_count_difference [Nonempty A]
    (label : A → G) (q : G →* H) (hK : HasNontrivialKernel q) (L : ℕ) (u : G) :
    liftCoefficientGap label q L u =
      (kernelSize q : ℝ) / (((kernelSize q : ℝ) - 1) * (Fintype.card A : ℝ) ^ L) *
        (count (q ∘ label) L 1 (q u) - count label L 1 u : ℤ) := by
  have hk : 1 < (kernelSize q : ℝ) := by exact_mod_cast one_lt_kernelSize q hK
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [liftCoefficientGap, maskedWalkPower, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_apply, walkOperator_mul_fibreAverage_apply, walkOperator_pow_apply, map_one]
  push_cast
  field_simp [(zero_lt_one.trans hk).ne', (sub_pos.mpr hk).ne', (pow_pos hd L).ne']
  ring

theorem liftCoefficientGap_eq_other_counts [Nonempty A]
    (label : A → G) (q : G →* H) (hK : HasNontrivialKernel q) (L : ℕ) (u : G) :
    liftCoefficientGap label q L u =
      (kernelSize q : ℝ) / (((kernelSize q : ℝ) - 1) * (Fintype.card A : ℝ) ^ L) *
        (∑ g ∈ (fibre q (q u)).erase u, count label L 1 g : ℤ) := by
  rw [liftCoefficientGap_eq_count_difference label q hK, fibre_count_gap]

theorem liftCoefficientGap_nonneg [Nonempty A]
    (label : A → G) (q : G →* H) (hK : HasNontrivialKernel q) (L : ℕ) (u : G) :
    0 ≤ liftCoefficientGap label q L u := by
  rw [liftCoefficientGap_eq_count_difference label q hK]
  exact mul_nonneg (kernelCountScale_pos (A := A) q hK L).le
    (by exact_mod_cast fibre_count_gap_nonneg label q L u)

theorem liftCoefficientGap_pos_iff [Nonempty A]
    (label : A → G) (q : G →* H) (hK : HasNontrivialKernel q) (L : ℕ) (u : G) :
    0 < liftCoefficientGap label q L u ↔
      ∃ w : List A, w.length = L ∧ q (value label w) = q u ∧ value label w ≠ u := by
  rw [liftCoefficientGap_eq_count_difference label q hK,
    mul_pos_iff_of_pos_left (kernelCountScale_pos (A := A) q hK L), Int.cast_pos,
    fibre_count_gap_pos_iff]

theorem liftCoefficientGap_one_eq_moment_gap [Nonempty A]
    (label : A → G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (hK : HasNontrivialKernel q)
    (L : ℕ) (hL : 0 < L) :
    liftCoefficientGap label q L 1 =
      quotientNormalizedMoment label q L - newNormalizedMoment label q L := by
  rw [liftCoefficientGap_eq_other_counts label q hK,
    normalized_old_sub_new_eq_kernel_counts label q hq inv hinv hK L hL, map_one]

theorem first_liftCoefficientGap_positive [Nonempty A]
    (M : GeneratingAlphabet A G) (q : G →* H) (hK : HasNontrivialKernel q) (u : G) :
    IsLeast {L : ℕ | 0 < liftCoefficientGap M.letter q L u} (M.secondLiftCost q hK u) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg, hn, hc⟩ := M.secondLiftCost_attained q hK u
    obtain ⟨w, hw, hl⟩ := M.wordLength_attained g
    change value M.letter w = g at hw
    apply (liftCoefficientGap_pos_iff M.letter q hK _ u).mpr
    exact ⟨w, hl.trans hc, hw ▸ hg, hw ▸ hn⟩
  · intro L hL
    obtain ⟨w, hw, hq, hn⟩ := (liftCoefficientGap_pos_iff M.letter q hK L u).mp hL
    exact (M.secondLiftCost_le q hK hq hn).trans (hw ▸ M.wordLength_le (w := w) rfl)

theorem first_liftCoefficientGap_at_quotient_plus_premium [Nonempty A]
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q)
    (hK : HasNontrivialKernel q) (u : G) :
    IsLeast {L : ℕ | 0 < liftCoefficientGap M.letter q L u}
      ((M.map q hq).wordLength (q u) + M.secondLiftPremium q hq hK u) := by
  rw [← M.secondLiftCost_eq_quotient_add_premium q hq hK u]
  exact first_liftCoefficientGap_positive M q hK u

/-- The first global moment difference determines the attained lower envelope
of first local coefficient onsets on all near distance layers. -/
theorem first_moment_mismatch_determines_local_onset_envelope [Nonempty A]
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) (hK : HasNontrivialKernel q)
    (Lstar : ℕ)
    (hfirst : IsLeast {L : ℕ | 0 < L ∧
      newNormalizedMoment M.letter q L ≠ quotientNormalizedMoment M.letter q L} Lstar)
    (r : ℕ) (hr : 2 * r ≤ Lstar) :
    IsLeast {L : ℕ | ∃ u : G, (M.map q hq).wordLength (q u) = r ∧ M.wordLength u = r ∧
      IsLeast {j : ℕ | 0 < liftCoefficientGap M.letter q j u} L} (Lstar - r) := by
  have hσ := first_normalized_moment_mismatch M q hq inv hinv hK
  have he : Lstar = M.kernelSystole q hK := le_antisymm (hfirst.2 hσ.1) (hσ.2 hfirst.1)
  rw [he] at hr ⊢
  have hsharp := M.sharp_secondLiftPremium_at_distance q hq hK r hr
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hy, hu, hp⟩ := hsharp.1
    refine ⟨u, hy, hu, ?_⟩
    have hlocal := first_liftCoefficientGap_at_quotient_plus_premium M q hq hK u
    rw [hy, hp] at hlocal
    rw [show M.kernelSystole q hK - r = r + (M.kernelSystole q hK - 2 * r) by omega]
    exact hlocal
  · rintro L ⟨u, hy, hu, hlocal⟩
    have hlocalLower :=
      (first_liftCoefficientGap_at_quotient_plus_premium M q hq hK u).2 hlocal.1
    have hp : M.kernelSystole q hK - 2 * r ≤ M.secondLiftPremium q hq hK u :=
      hsharp.2 ⟨u, hy, hu, rfl⟩
    rw [hy] at hlocalLower
    omega

omit [Group H] [Fintype H] in
theorem first_walkCoefficient_positive [Nonempty A] (M : GeneratingAlphabet A G) (g : G) :
    IsLeast {L : ℕ | 0 < (walkOperator M.letter ^ L) 1 g} (M.wordLength g) := by
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hpos (L : ℕ) : 0 < (walkOperator M.letter ^ L) 1 g ↔
      ∃ w : List A, w.length = L ∧ M.value w = g := by
    rw [walkOperator_pow_apply, div_pos_iff_of_pos_right (pow_pos hd L), Int.cast_pos]
    simpa only [one_mul, value, GeneratingAlphabet.value] using count_pos_iff M.letter L 1 g
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hl⟩ := M.wordLength_attained g
    exact (hpos _).mpr ⟨w, hl, hw⟩
  · intro L h
    obtain ⟨w, hw, hval⟩ := (hpos L).mp h
    exact hw ▸ M.wordLength_le hval

end QMSG.MarkedWalk
