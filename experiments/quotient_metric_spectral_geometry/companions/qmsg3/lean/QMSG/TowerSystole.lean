import QMSG.KernelSystole

namespace QMSG.GeneratingAlphabet

universe u v w x

variable {A : Type u} {G : Type v} {H : Type w} {Q : Type x}
variable [Group G] [Group H] [Group Q]

theorem comp_hasNontrivialKernel_of_left (q : G →* H) (r : H →* Q)
    (hK : HasNontrivialKernel q) : HasNontrivialKernel (r.comp q) := by
  obtain ⟨g, hg, hn⟩ := hK
  exact ⟨g, by simp [hg], hn⟩

/-- A first nonidentity projection gives the lower bound. A shortest
word at the lower step can be read using the same marks upstairs. -/
theorem kernelSystole_comp (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (r : H →* Q)
    (hqK : HasNontrivialKernel q) (hrK : HasNontrivialKernel r) :
    M.kernelSystole (r.comp q) (comp_hasNontrivialKernel_of_left q r hqK) =
      min (M.kernelSystole q hqK) ((M.map q hq).kernelSystole r hrK) := by
  let hK := comp_hasNontrivialKernel_of_left q r hqK
  apply le_antisymm
  · apply le_min
    · obtain ⟨g, hg, hn, hl⟩ := M.kernelSystole_attained q hqK
      exact (M.kernelSystole_le _ hK (by simp [hg]) hn).trans_eq hl
    · obtain ⟨y, hy, hn, hl⟩ := (M.map q hq).kernelSystole_attained r hrK
      obtain ⟨g, hg, hlen, _⟩ := M.fibre_minimum_attained q hq y
      have hne : g ≠ 1 := by
        intro he
        exact hn (by simpa [he] using hg.symm)
      exact (M.kernelSystole_le _ hK
        (by simpa [MonoidHom.comp_apply, hg] using hy) hne).trans_eq (hlen.trans hl)
  · obtain ⟨g, hg, hn, hl⟩ := M.kernelSystole_attained (r.comp q) hK
    rw [← hl]
    by_cases he : q g = 1
    · exact (min_le_left _ _).trans (M.kernelSystole_le q hqK he hn)
    · exact (min_le_right _ _).trans
        (((M.map q hq).kernelSystole_le r hrK hg he).trans (M.quotient_wordLength_le q hq g))

/-- A certificate of successive quotients, with the actual projected
alphabet and the list of adjacent systoles, in top-to-bottom order. -/
inductive SystoleTower (A : Type u) :
    ∀ {G H : Type v} [Group G] [Group H], GeneratingAlphabet A G → (G →* H) → List ℕ → Prop
  | single {G H : Type v} [Group G] [Group H] (M : GeneratingAlphabet A G)
      (q : G →* H) (_ : Function.Surjective q) (hK : HasNontrivialKernel q) :
      SystoleTower A M q [M.kernelSystole q hK]
  | step {G H Q : Type v} [Group G] [Group H] [Group Q]
      (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q)
      (hK : HasNontrivialKernel q) (r : H →* Q) {ns : List ℕ}
      (_ : SystoleTower A (M.map q hq) r ns) :
      SystoleTower A M (r.comp q) (M.kernelSystole q hK :: ns)

theorem SystoleTower.surjective {G H : Type v} [Group G] [Group H]
    {M : GeneratingAlphabet A G} {q : G →* H} {ns : List ℕ}
    (T : SystoleTower A M q ns) : Function.Surjective q := by
  induction T with
  | single _ _ hq _ => exact hq
  | step _ _ hq _ _ _ ih => exact ih.comp hq

/-- A nonempty finite tower has a composite systole equal to the least
entry in its list of adjacent systoles. -/
theorem SystoleTower.isLeast {G H : Type v} [Group G] [Group H]
    {M : GeneratingAlphabet A G} {q : G →* H} {ns : List ℕ}
    (T : SystoleTower A M q ns) :
    ∃ hK : HasNontrivialKernel q, IsLeast {n : ℕ | n ∈ ns} (M.kernelSystole q hK) := by
  induction T with
  | single M q hq hK =>
    exact ⟨hK, by simp [IsLeast, lowerBounds]⟩
  | step M q hq hK r T ih =>
    obtain ⟨hrK, hmin⟩ := ih
    refine ⟨comp_hasNontrivialKernel_of_left q r hK, ?_⟩
    rw [kernelSystole_comp M q hq r hK hrK]
    refine ⟨?_, ?_⟩
    · by_cases h : M.kernelSystole q hK ≤ (M.map q hq).kernelSystole r hrK
      · rw [min_eq_left h]
        exact List.mem_cons_self
      · rw [min_eq_right (le_of_not_ge h)]
        exact List.mem_cons_of_mem _ hmin.1
    · intro n hn
      rcases List.mem_cons.mp hn with he | he
      · rw [he]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hmin.2 he)

theorem kernelRadius_comp_bounds [Fintype G] [Fintype H]
    (M : GeneratingAlphabet A G) (q : G →* H) (hq : Function.Surjective q)
    (r : H →* Q) (hr : Function.Surjective r) :
    max (M.kernelRadius q) ((M.map q hq).kernelRadius r) ≤ M.kernelRadius (r.comp q) ∧
      M.kernelRadius (r.comp q) ≤ M.kernelRadius q + (M.map q hq).kernelRadius r := by
  constructor
  · apply max_le
    · obtain ⟨g, hg, hl⟩ := M.kernelRadius_attained q
      exact hl ▸ M.wordLength_le_kernelRadius (r.comp q) (by simp [hg])
    · obtain ⟨y, hy, hl⟩ := (M.map q hq).kernelRadius_attained r
      obtain ⟨g, hg, hlen, _⟩ := M.fibre_minimum_attained q hq y
      rw [← hl, ← hlen]
      exact M.wordLength_le_kernelRadius (r.comp q) (by simpa [MonoidHom.comp_apply, hg] using hy)
  · obtain ⟨g, hg, hl⟩ := M.kernelRadius_attained (r.comp q)
    rw [← hl, ← M.premium_of_mem_kernel (r.comp q) (hr.comp hq) hg,
      M.premium_tower q hq r hr g]
    exact Nat.add_le_add (M.premium_le_kernelRadius q hq g)
      ((M.map q hq).premium_le_kernelRadius r hr (q g))

end QMSG.GeneratingAlphabet
