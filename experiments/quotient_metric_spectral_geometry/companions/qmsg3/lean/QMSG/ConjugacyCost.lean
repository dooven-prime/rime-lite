import QMSG.QuotientCost

/-! A conjugacy action that factors through a marked quotient incurs
only the cost of a shortest quotient conjugator, not its original lift. -/

namespace QMSG.GeneratingAlphabet

variable {A G H : Type*} [Group G] [Group H]

theorem wordLength_conjugate_le (M : GeneratingAlphabet A G) (s g : G) :
    M.wordLength (s * g * s⁻¹) ≤ M.wordLength g + 2 * M.wordLength s := by
  have h := M.wordLength_mul_le (s * g) s⁻¹
  rw [M.wordLength_inv] at h
  have hg := M.wordLength_mul_le s g
  omega

/-- The hypothesis says the conjugation of this target is determined by
the image of the conjugator. The symmetric bounds use the same short lift. -/
theorem conjugate_cost_gap_le_quotient (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (s g h : G)
    (hact : ∀ t, q t = q s → t * g * t⁻¹ = h) :
    M.wordLength h ≤ M.wordLength g + 2 * (M.map q hq).wordLength (q s) ∧
    M.wordLength g ≤ M.wordLength h + 2 * (M.map q hq).wordLength (q s) := by
  obtain ⟨t, ht, hl, _⟩ := M.fibre_minimum_attained q hq (q s)
  have hc := hact t ht
  have ha := M.wordLength_conjugate_le t g
  rw [hc, hl] at ha
  have hb := M.wordLength_conjugate_le t⁻¹ h
  have he : t⁻¹ * h * t⁻¹⁻¹ = g := by
    rw [← hc]
    simp [mul_assoc]
  rw [he, M.wordLength_inv, hl] at hb
  exact ⟨ha, hb⟩

end QMSG.GeneratingAlphabet
