import QMSG.QuotientCost

/-! Finite quotient fibres: attained maximum, amplitude, and the kernel fibre. -/

namespace QMSG.GeneratingAlphabet

universe u v w

variable {A : Type u} {G : Type v} {Q : Type w}
variable [Group G] [Group Q] [Fintype G]

noncomputable def fibreMaximum (M : GeneratingAlphabet A G) (q : G →* Q) (y : Q) : ℕ := by
  classical
  exact (Finset.univ.filter fun g => q g = y).sup M.wordLength

theorem wordLength_le_fibreMaximum (M : GeneratingAlphabet A G) (q : G →* Q)
    {g : G} {y : Q} (hg : q g = y) : M.wordLength g ≤ M.fibreMaximum q y := by
  classical
  exact Finset.le_sup (f := M.wordLength) (by simp [hg])

theorem fibreMaximum_attained (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (y : Q) :
    ∃ g : G, q g = y ∧ M.wordLength g = M.fibreMaximum q y := by
  classical
  obtain ⟨g, hg⟩ := hq y
  have hne : (Finset.univ.filter fun g : G => q g = y).Nonempty := ⟨g, by simp [hg]⟩
  obtain ⟨h, hh, heq⟩ := Finset.exists_mem_eq_sup _ hne M.wordLength
  exact ⟨h, (Finset.mem_filter.mp hh).2, heq.symm⟩

/-- The subtracted quotient distance is the attained fibre minimum. -/
noncomputable def fibreAmplitude (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (y : Q) : ℕ :=
  M.fibreMaximum q y - (M.map q hq).wordLength y

theorem premium_le_fibreAmplitude (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (g : G) :
    M.premium q hq g ≤ M.fibreAmplitude q hq (q g) := by
  have h := M.wordLength_le_fibreMaximum q (g := g) rfl
  simp only [premium, fibreAmplitude]
  omega

theorem fibreAmplitude_attained (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (y : Q) :
    ∃ g : G, q g = y ∧ M.premium q hq g = M.fibreAmplitude q hq y := by
  obtain ⟨g, hg, hlen⟩ := M.fibreMaximum_attained q hq y
  exact ⟨g, hg, by simp [premium, fibreAmplitude, hg, hlen]⟩

/-- Both endpoints of the fibre cost range are literal attainable elements. -/
theorem fibre_cost_range_attained (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (y : Q) :
    ∃ lo hi : G, q lo = y ∧ q hi = y ∧
      M.wordLength lo = (M.map q hq).wordLength y ∧
      M.wordLength hi - M.wordLength lo = M.fibreAmplitude q hq y ∧
      ∀ g : G, q g = y → M.wordLength lo ≤ M.wordLength g ∧
        M.wordLength g ≤ M.wordLength hi := by
  obtain ⟨lo, hlo, hmin, hbound⟩ := M.fibre_minimum_attained q hq y
  obtain ⟨hi, hhi, hmax⟩ := M.fibreMaximum_attained q hq y
  refine ⟨lo, hi, hlo, hhi, hmin, ?_, ?_⟩
  · simp [hmin, hmax, fibreAmplitude]
  · intro g hg
    exact ⟨hbound g hg, hmax ▸ M.wordLength_le_fibreMaximum q hg⟩

theorem fibreAmplitude_le_kernelRadius (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (y : Q) : M.fibreAmplitude q hq y ≤ M.kernelRadius q := by
  obtain ⟨g, _, hg⟩ := M.fibreAmplitude_attained q hq y
  rw [← hg]
  exact M.premium_le_kernelRadius q hq g

@[simp] theorem fibreAmplitude_one (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) : M.fibreAmplitude q hq 1 = M.kernelRadius q := by
  simp only [fibreAmplitude, wordLength_one, Nat.sub_zero]
  rfl

end QMSG.GeneratingAlphabet
