import QMSG.KernelSystole
import QMSG.SL2HeightObstruction

namespace QMSG.GeneratingAlphabet

variable {A G H Q : Type*} [Group G] [Group H] [Group Q]

/-- Literal words that are missed at the bottom and detected at the top,
not just their cardinality or minimum length. -/
def truncatedKernelWords (M : GeneratingAlphabet A G) (q : G →* Q) (B : ℕ) : Set (List A) :=
  {w | w.length ≤ B ∧ q (M.value w) = 1 ∧ M.value w ≠ 1}

/-- A change of top contributes exactly the words returning in the
intermediate group but not in the source. The two parts are disjoint. -/
theorem truncatedKernelWords_comp (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (r : H →* Q) (B : ℕ) :
    M.truncatedKernelWords (r.comp q) B =
      (M.map q hq).truncatedKernelWords r B ∪ M.truncatedKernelWords q B ∧
      Disjoint ((M.map q hq).truncatedKernelWords r B) (M.truncatedKernelWords q B) := by
  constructor
  · ext w
    simp only [truncatedKernelWords, Set.mem_ofPred_eq, Set.mem_union, M.map_value,
      MonoidHom.comp_apply]
    constructor
    · rintro ⟨hlen, hr, hn⟩
      by_cases he : q (M.value w) = 1
      · exact Or.inr ⟨hlen, he, hn⟩
      · exact Or.inl ⟨hlen, hr, he⟩
    · rintro (⟨hlen, hr, hn⟩ | ⟨hlen, hq', hn⟩)
      · exact ⟨hlen, hr, fun he => hn (by simp [he])⟩
      · exact ⟨hlen, by simp [hq'], hn⟩
  · refine Set.disjoint_left.mpr fun w hw hz => ?_
    exact hw.2.2 (by simpa only [M.map_value] using hz.2.1)

theorem truncatedKernelWords_eq_empty_iff (M : GeneratingAlphabet A G)
    (q : G →* H) (hqK : HasNontrivialKernel q) (B : ℕ) :
    M.truncatedKernelWords q B = ∅ ↔ B < M.kernelSystole q hqK := by
  constructor
  · intro hempty
    by_contra! h
    obtain ⟨g, hg, hn, hl⟩ := M.kernelSystole_attained q hqK
    obtain ⟨w, hw, hlen⟩ := M.wordLength_attained g
    have hmem : w ∈ M.truncatedKernelWords q B := ⟨hlen.trans_le (hl.trans_le h),
      by rwa [hw], by rwa [hw]⟩
    simp [hempty] at hmem
  · intro hb
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hw.2.2 (M.kernel_word_eq_one_of_length_lt q hqK hw.2.1 (hw.1.trans_lt hb))

/-- A sharp cutoff for preserving the whole literal-word profile while
increasing the top, not merely for preserving its first positive length. -/
theorem truncatedKernelWords_comp_eq_lower_iff (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hqK : HasNontrivialKernel q)
    (r : H →* Q) (B : ℕ) :
    M.truncatedKernelWords (r.comp q) B = (M.map q hq).truncatedKernelWords r B ↔
      B < M.kernelSystole q hqK := by
  obtain ⟨he, hd⟩ := M.truncatedKernelWords_comp q hq r B
  rw [he, ← M.truncatedKernelWords_eq_empty_iff q hqK B]
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact Set.disjoint_left.mp hd (h ▸ Set.mem_union_right _ hw) hw
  · intro h
    rw [h, Set.union_empty]

/-- Splitting a shortest word gives two endpoints in the same quotient
fibre. Their summed cost is exact, not merely a feasible upper bound. -/
theorem kernel_ball_iff_short_pair (M : GeneratingAlphabet A G)
    (q : G →* H) {g : G} (hg : q g = 1) (R : ℕ) :
    M.wordLength g ≤ 2 * R ↔ ∃ a b : G, M.wordLength a ≤ R ∧ M.wordLength b ≤ R ∧
      q a = q b ∧ a⁻¹ * b = g ∧ M.wordLength a + M.wordLength b = M.wordLength g := by
  constructor
  · intro hlen
    obtain ⟨w, hw, hsize⟩ := M.wordLength_attained g
    let a := (M.value (w.take R))⁻¹
    let b := M.value (w.drop R)
    have hab : a⁻¹ * b = g := by
      dsimp [a, b]
      rw [inv_inv, ← M.value_append, List.take_append_drop, hw]
    have ha : M.wordLength a ≤ (w.take R).length := by
      change M.wordLength (M.value (w.take R))⁻¹ ≤ _
      rw [M.wordLength_inv]
      exact M.wordLength_le rfl
    have hb : M.wordLength b ≤ (w.drop R).length := M.wordLength_le rfl
    have hq : q a = q b := by
      have h := congrArg q hab
      rw [map_mul, map_inv, hg] at h
      exact inv_mul_eq_one.mp h
    have hsum := M.wordLength_mul_le a⁻¹ b
    rw [hab, M.wordLength_inv] at hsum
    rw [List.length_take] at ha
    rw [List.length_drop] at hb
    exact ⟨a, b, by omega, by omega, hq, hab, by omega⟩
  · rintro ⟨a, b, ha, hb, _, _, h⟩
    omega

end QMSG.GeneratingAlphabet

namespace QMSG.SL2Tower

/-- For a prescribed length cutoff, two sufficiently high moduli test
the same literal returns. Divisibility between the moduli is unnecessary. -/
theorem integerWordMod_return_iff_above_cutoff (d n B : ℕ) (w : List ElementaryMark)
    (hw : w.length ≤ B) (hd : (2 : ℤ) ^ B + 1 < d) (hn : (2 : ℤ) ^ B + 1 < n) :
    integerWordMod d w = 1 ↔ integerWordMod n w = 1 := by
  have hpow : (2 : ℤ) ^ w.length ≤ 2 ^ B :=
    pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hw
  constructor
  · intro hlo
    by_contra hhi
    have := modulus_le_height_of_nonidentity_kernel_word d n w hlo hhi
    omega
  · intro hlo
    by_contra hhi
    have := modulus_le_height_of_nonidentity_kernel_word n d w hlo hhi
    omega

end QMSG.SL2Tower
