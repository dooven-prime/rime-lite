import QMSG.SL2AdjointAction

namespace QMSG.GeneratingAlphabet

variable {A G H : Type*} [Group G] [Group H]

/-- A path may use genuine cost symmetries as free steps. They need
not preserve the individual conjugacy classes. -/
inductive ConjugationPath (M : GeneratingAlphabet A G) (free : G → G → Prop) :
    G → G → ℕ → Prop
  | nil (g) : ConjugationPath M free g g 0
  | paid {g h} {n} (a : A) :
      ConjugationPath M free (M.letter a * g * (M.letter a)⁻¹) h n →
      ConjugationPath M free g h (n + 1)
  | zero {g z h} {n} : free g z → ConjugationPath M free z h n → ConjugationPath M free g h n

theorem ConjugationPath.cost_gap {M : GeneratingAlphabet A G} {free : G → G → Prop}
    (hfree : ∀ g h, free g h → M.wordLength g = M.wordLength h)
    {g h : G} {n : ℕ} (route : ConjugationPath M free g h n) :
    M.wordLength h ≤ M.wordLength g + 2 * n ∧
      M.wordLength g ≤ M.wordLength h + 2 * n := by
  induction route with
  | nil => simp
  | @paid g h n a _ ih =>
    let s := M.letter a
    have hs : M.wordLength s ≤ 1 := M.wordLength_le (w := [a]) (by simp [s])
    have hf := M.wordLength_conjugate_le s g
    have hb := M.wordLength_conjugate_le s⁻¹ (s * g * s⁻¹)
    rw [M.wordLength_inv] at hb
    have he : s⁻¹ * (s * g * s⁻¹) * s⁻¹⁻¹ = g := by simp [mul_assoc]
    rw [he] at hb
    rcases ih with ⟨hi, hj⟩
    change M.wordLength h ≤ M.wordLength (s * g * s⁻¹) + 2 * n at hi
    change M.wordLength (s * g * s⁻¹) ≤ M.wordLength h + 2 * n at hj
    omega
  | zero hx _ ih => simpa only [hfree _ _ hx] using ih

/-- Minimize over the possible projected conjugators, not over all
elements of the group acting on the orbit. -/
theorem conjugate_cost_gap_le_shortest_projected
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q)
    (act : H → G → G) (g h : G) (D : ℕ)
    (hact : ∀ s, s * g * s⁻¹ = act (q s) g)
    (hD : IsLeast {n : ℕ | ∃ s : H, act s g = h ∧ (M.map q hq).wordLength s = n} D) :
    M.wordLength h ≤ M.wordLength g + 2 * D ∧
      M.wordLength g ≤ M.wordLength h + 2 * D := by
  obtain ⟨u, hu, hlen⟩ := hD.1
  obtain ⟨s, hs⟩ := hq u
  have hh := M.conjugate_cost_gap_le_quotient q hq s g h (fun t ht => by rw [hact, ht, hs, hu])
  simpa only [hs, hlen] using hh

end QMSG.GeneratingAlphabet
