import QMSG.KernelSpectralBound
import QMSG.KernelSystole

namespace QMSG.MarkedWalk

open GeneratingAlphabet
open scoped BigOperators Matrix

attribute [local instance] Classical.decEq

variable {A G H : Type*} [Fintype A] [Group G] [Group H] [Fintype G] [Fintype H]

private theorem count_nonneg {F : Type*} [Group F]
    (label : A → F) (L : ℕ) (x y : F) : 0 ≤ count label L x y := by
  unfold count
  positivity

/-- Quotient counts omit endpoint identity within a fibre. Subtracting the
count at one representative leaves precisely the other endpoints. -/
theorem fibre_count_gap (label : A → G) (q : G →* H) (L : ℕ) (u : G) :
    count (q ∘ label) L 1 (q u) - count label L 1 u =
      ∑ g ∈ (fibre q (q u)).erase u, count label L 1 g := by
  have hp := count_pushforward label q L 1 (q u)
  simp only [map_one, ← Finset.sum_filter] at hp
  change (∑ g ∈ fibre q (q u), count label L 1 g) = _ at hp
  have he := Finset.add_sum_erase (fibre q (q u)) (fun g => count label L 1 g) (a := u)
    (by simp [fibre])
  rw [← hp, ← he]
  ring

theorem fibre_count_gap_nonneg (label : A → G) (q : G →* H) (L : ℕ) (u : G) :
    0 ≤ count (q ∘ label) L 1 (q u) - count label L 1 u := by
  rw [fibre_count_gap]
  exact Finset.sum_nonneg (fun g _ => count_nonneg label L 1 g)

theorem fibre_count_gap_pos_iff (label : A → G) (q : G →* H) (L : ℕ) (u : G) :
    0 < count (q ∘ label) L 1 (q u) - count label L 1 u ↔
      ∃ w : List A, w.length = L ∧ q (value label w) = q u ∧ value label w ≠ u := by
  rw [fibre_count_gap, Finset.sum_pos_iff_of_nonneg (fun g _ => count_nonneg label L 1 g)]
  constructor
  · rintro ⟨g, hg, hpos⟩
    obtain ⟨w, hw, he⟩ := (count_pos_iff label L 1 g).mp hpos
    have hv : value label w = g := by simpa only [one_mul] using he
    exact ⟨w, hw, by simpa [fibre, hv] using Finset.mem_of_mem_erase hg,
      fun hn => Finset.ne_of_mem_erase hg (hv.symm.trans hn)⟩
  · rintro ⟨w, hw, hq, hne⟩
    exact ⟨value label w, by simp [fibre, hq, hne],
      (count_pos_iff label L 1 _).mpr ⟨w, hw, one_mul _⟩⟩

/-- Extra quotient returns are precisely words ending at nonidentity kernel elements. -/
theorem return_count_gap (label : A → G) (q : G →* H) (L : ℕ) :
    count (q ∘ label) L 1 1 - count label L 1 1 =
      ∑ g ∈ (fibre q 1).erase 1, count label L 1 g := by
  simpa only [map_one] using fibre_count_gap label q L (1 : G)

theorem return_count_eq_iff_no_kernel_word (label : A → G) (q : G →* H) (L : ℕ) :
    count label L 1 1 = count (q ∘ label) L 1 1 ↔
      ∀ w : List A, w.length = L → q (value label w) = 1 → value label w = 1 := by
  have hgap := return_count_gap label q L
  constructor
  · intro he w hw hq
    by_contra hne
    have hm : value label w ∈ (fibre q 1).erase 1 := by simp [fibre, hne, hq]
    have hv := (count_pos_iff label L 1 (value label w)).mpr ⟨w, hw, one_mul _⟩
    have hp : 0 < ∑ g ∈ (fibre q 1).erase 1, count label L 1 g :=
      Finset.sum_pos' (fun g _ => count_nonneg label L 1 g) ⟨_, hm, hv⟩
    omega
  · intro h
    have hz : (∑ g ∈ (fibre q 1).erase 1, count label L 1 g) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have hs : 0 ≤ count label L 1 g := count_nonneg label L 1 g
      by_contra hne
      obtain ⟨w, hw, hv⟩ := (count_pos_iff label L 1 g).mp (by omega)
      simp only [one_mul] at hv
      have hker : q g = 1 := by simpa [fibre] using (Finset.mem_of_mem_erase hg)
      exact (Finset.ne_of_mem_erase hg) (hv ▸ h w hw (hv.symm ▸ hker))
    omega

theorem return_count_eq_of_lt_systole (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) (L : ℕ) (hL : L < M.kernelSystole q hK) :
    count M.letter L 1 1 = count (q ∘ M.letter) L 1 1 := by
  apply (return_count_eq_iff_no_kernel_word M.letter q L).mpr
  intro w hw hq
  exact M.kernel_word_eq_one_of_length_lt q hK hq (hw.symm ▸ hL)

theorem return_count_lt_at_systole (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) :
    count M.letter (M.kernelSystole q hK) 1 1 <
      count (q ∘ M.letter) (M.kernelSystole q hK) 1 1 := by
  let L := M.kernelSystole q hK
  obtain ⟨g, hg, hn, hL⟩ := M.kernelSystole_attained q hK
  obtain ⟨w, hval, hlen⟩ := M.wordLength_attained g
  have hm : g ∈ (fibre q 1).erase 1 := by simp [fibre, hg, hn]
  have hp : 0 < ∑ z ∈ (fibre q 1).erase 1, count M.letter L 1 z := by
    apply Finset.sum_pos' (fun z _ => count_nonneg M.letter L 1 z)
    exact ⟨g, hm, (count_pos_iff M.letter L 1 g).mpr
      ⟨w, hlen.trans hL, (one_mul _).trans hval⟩⟩
  have hgap := return_count_gap M.letter q L
  rw [← hgap] at hp
  exact sub_pos.mp hp

omit [Fintype H] in
theorem one_lt_kernelSize (q : G →* H) (hK : HasNontrivialKernel q) :
    1 < kernelSize q := by
  obtain ⟨g, hg, hn⟩ := hK
  have ht : 1 < (fibre q 1).card := Finset.one_lt_card_iff.mpr
    ⟨g, 1, by simp [fibre, hg], by simp [fibre], hn⟩
  unfold kernelSize
  exact_mod_cast ht

/-- Positive-order trace normalized by the dimension of the new subspace. -/
noncomputable def newNormalizedMoment (label : A → G) (q : G →* H) (L : ℕ) : ℝ :=
  (newWalkBlock label q ^ L).trace / ((Fintype.card G : ℝ) - Fintype.card H)

noncomputable def quotientNormalizedMoment (label : A → G) (q : G →* H) (L : ℕ) : ℝ :=
  (walkOperator (q ∘ label) ^ L).trace / (Fintype.card H : ℝ)

/-- At positive orders, the normalized new-minus-old moment is a positive
multiple of the signed difference of the two literal return counts. -/
theorem normalized_moment_gap [Nonempty A]
    (label : A → G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (hK : HasNontrivialKernel q)
    (L : ℕ) (hL : 0 < L) :
    newNormalizedMoment label q L - quotientNormalizedMoment label q L =
      (kernelSize q : ℝ) / (((kernelSize q : ℝ) - 1) * (Fintype.card A : ℝ) ^ L) *
        (count label L 1 1 - count (q ∘ label) L 1 1 : ℤ) := by
  have hk : 1 < (kernelSize q : ℝ) := by exact_mod_cast one_lt_kernelSize q hK
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hdim :
      (kernelSize q : ℝ) * (Fintype.card H : ℝ) - Fintype.card H =
        ((kernelSize q : ℝ) - 1) * (Fintype.card H : ℝ) := by ring
  rw [newNormalizedMoment, quotientNormalizedMoment, trace_newWalkBlock_pos label q hq inv hinv L hL,
    trace_walkOperator_pow, card_source_real q hq, hdim]
  push_cast
  field_simp [hm.ne', (sub_pos.mpr hk).ne', (pow_pos hd L).ne']
  ring

theorem normalized_old_sub_new_eq_kernel_counts [Nonempty A]
    (label : A → G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (hK : HasNontrivialKernel q)
    (L : ℕ) (hL : 0 < L) :
    quotientNormalizedMoment label q L - newNormalizedMoment label q L =
      (kernelSize q : ℝ) / (((kernelSize q : ℝ) - 1) * (Fintype.card A : ℝ) ^ L) *
        (∑ g ∈ (fibre q 1).erase 1, count label L 1 g : ℤ) := by
  rw [← return_count_gap, ← neg_sub (newNormalizedMoment label q L),
    normalized_moment_gap label q hq inv hinv hK L hL]
  push_cast
  ring

omit [Fintype H] in
theorem kernelCountScale_pos [Nonempty A] (q : G →* H) (hK : HasNontrivialKernel q) (L : ℕ) :
    0 < (kernelSize q : ℝ) / (((kernelSize q : ℝ) - 1) * (Fintype.card A : ℝ) ^ L) := by
  have hk : 1 < (kernelSize q : ℝ) := by exact_mod_cast one_lt_kernelSize q hK
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact div_pos (zero_lt_one.trans hk) (mul_pos (sub_pos.mpr hk) (pow_pos hd L))

theorem normalized_new_moment_le_old [Nonempty A]
    (label : A → G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (hK : HasNontrivialKernel q)
    (L : ℕ) (hL : 0 < L) :
    newNormalizedMoment label q L ≤ quotientNormalizedMoment label q L := by
  apply sub_nonneg.mp
  rw [normalized_old_sub_new_eq_kernel_counts label q hq inv hinv hK L hL, ← return_count_gap]
  apply mul_nonneg (kernelCountScale_pos (A := A) q hK L).le
  have h := fibre_count_gap_nonneg label q L (1 : G)
  simp only [map_one] at h
  exact_mod_cast h

theorem normalized_moment_strict_iff_kernel_word [Nonempty A]
    (label : A → G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (hK : HasNontrivialKernel q)
    (L : ℕ) (hL : 0 < L) :
    newNormalizedMoment label q L < quotientNormalizedMoment label q L ↔
      ∃ w : List A, w.length = L ∧ q (value label w) = 1 ∧ value label w ≠ 1 := by
  rw [← sub_pos, normalized_old_sub_new_eq_kernel_counts label q hq inv hinv hK L hL,
    mul_pos_iff_of_pos_left (kernelCountScale_pos (A := A) q hK L), Int.cast_pos, ← return_count_gap]
  simpa only [map_one] using fibre_count_gap_pos_iff label q L (1 : G)

theorem normalized_moments_match_before_systole [Nonempty A]
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) (hK : HasNontrivialKernel q)
    (L : ℕ) (hL : 0 < L) (hshort : L < M.kernelSystole q hK) :
    newNormalizedMoment M.letter q L = quotientNormalizedMoment M.letter q L := by
  apply sub_eq_zero.mp
  rw [normalized_moment_gap M.letter q hq inv hinv hK L hL,
    return_count_eq_of_lt_systole M q hK L hshort, sub_self, Int.cast_zero, mul_zero]

theorem normalized_new_moment_lt_at_systole [Nonempty A]
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) (hK : HasNontrivialKernel q) :
    let L := M.kernelSystole q hK
    newNormalizedMoment M.letter q L < quotientNormalizedMoment M.letter q L := by
  dsimp only
  apply sub_neg.mp
  rw [normalized_moment_gap M.letter q hq inv hinv hK _ (M.kernelSystole_pos q hK)]
  have hk : 1 < (kernelSize q : ℝ) := by exact_mod_cast one_lt_kernelSize q hK
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  apply mul_neg_of_pos_of_neg
  · exact div_pos (zero_lt_one.trans hk) (mul_pos (sub_pos.mpr hk) (pow_pos hd _))
  · exact_mod_cast sub_neg.mpr (return_count_lt_at_systole M q hK)

/-- The first positive order separating the normalized spectral moments
is exactly the least length of a nonidentity kernel word. -/
theorem first_normalized_moment_mismatch [Nonempty A]
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) (hK : HasNontrivialKernel q) :
    IsLeast {L : ℕ | 0 < L ∧ newNormalizedMoment M.letter q L ≠ quotientNormalizedMoment M.letter q L}
      (M.kernelSystole q hK) := by
  refine ⟨⟨M.kernelSystole_pos q hK,
    (normalized_new_moment_lt_at_systole M q hq inv hinv hK).ne⟩, ?_⟩
  intro L h
  exact le_of_not_gt (fun hs => h.2
    (normalized_moments_match_before_systole M q hq inv hinv hK L h.1 hs))

theorem returnDefect_eq_before_systole (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) (s : ℕ) (hs : 2 * s < M.kernelSystole q hK) :
    returnDefect M.letter q s = (kernelSize q - 1) * count (q ∘ M.letter) (2 * s) 1 1 := by
  rw [returnDefect, return_count_eq_of_lt_systole M q hK _ hs]
  ring

theorem strict_return_test_fails_before_systole (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) (s : ℕ) (hs : 2 * s < M.kernelSystole q hK) :
    2 * count (q ∘ M.letter) (2 * s) 1 1 ≤ kernelSize q * count M.letter (2 * s) 1 1 := by
  rw [return_count_eq_of_lt_systole M q hK _ hs]
  exact mul_le_mul_of_nonneg_right (by have := one_lt_kernelSize q hK; omega)
    (count_nonneg (q ∘ M.letter) (2 * s) 1 1)

theorem return_test_eq_before_systole_of_kernelSize_two (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) (hk : kernelSize q = 2)
    (s : ℕ) (hs : 2 * s < M.kernelSystole q hK) :
    kernelSize q * count M.letter (2 * s) 1 1 = 2 * count (q ∘ M.letter) (2 * s) 1 1 := by
  rw [hk, return_count_eq_of_lt_systole M q hK _ hs]

end QMSG.MarkedWalk
