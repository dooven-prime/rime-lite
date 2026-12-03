import QMSG.WordMetric
import Mathlib.Data.Finset.Lattice.Fold

/-! Every quotient below retains the same letter type, inverse-letter map,
and unit costs. Projected identity letters and repeated images are allowed. -/

namespace QMSG.GeneratingAlphabet

universe u v w x

variable {A : Type u} {G : Type v} {Q : Type w} {R : Type x}
variable [Group G] [Group Q] [Group R]

def map (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) : GeneratingAlphabet A Q where
  letter := fun a => q (M.letter a)
  inverse := M.inverse
  letter_inverse a := by simp [M.letter_inverse]
  generates y := by
    obtain ⟨g, rfl⟩ := hq y
    obtain ⟨w, hw⟩ := M.generates g
    refine ⟨w, ?_⟩
    simpa only [List.map_map, Function.comp_def, map_list_prod] using congrArg q hw

@[simp] theorem map_value (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (w : List A) :
    (M.map q hq).value w = q (M.value w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
      change q (M.letter a) * (M.map q hq).value w =
        q (M.letter a * M.value w)
      rw [map_mul, ih]

theorem quotient_wordLength_le (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (g : G) :
    (M.map q hq).wordLength (q g) ≤ M.wordLength g := by
  obtain ⟨w, hw, hlw⟩ := M.wordLength_attained g
  have hv : (M.map q hq).value w = q g := by simp [hw]
  simpa [hlw] using (M.map q hq).wordLength_le hv

/-- The shortest quotient word has a literal lift attaining the fibre minimum. -/
theorem fibre_minimum_attained (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (y : Q) :
    ∃ g : G, q g = y ∧ M.wordLength g = (M.map q hq).wordLength y ∧
      ∀ h : G, q h = y → M.wordLength g ≤ M.wordLength h := by
  obtain ⟨w, hw, hlw⟩ := (M.map q hq).wordLength_attained y
  have hqy : q (M.value w) = y := by simpa using hw
  have hle := M.wordLength_le (g := M.value w) rfl
  have hrev := M.quotient_wordLength_le q hq (M.value w)
  rw [hqy] at hrev
  have heq : M.wordLength (M.value w) = (M.map q hq).wordLength y := by omega
  refine ⟨M.value w, hqy, heq, ?_⟩
  intro h hh
  rw [heq, ← hh]
  exact M.quotient_wordLength_le q hq h

noncomputable def premium (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (g : G) : ℕ :=
  M.wordLength g - (M.map q hq).wordLength (q g)

theorem wordLength_eq_quotient_add_premium (M : GeneratingAlphabet A G)
    (q : G →* Q) (hq : Function.Surjective q) (g : G) :
    M.wordLength g = (M.map q hq).wordLength (q g) + M.premium q hq g := by
  have h := M.quotient_wordLength_le q hq g
  simp only [premium]
  omega

@[simp] theorem premium_of_mem_kernel (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) {g : G} (hg : q g = 1) :
    M.premium q hq g = M.wordLength g := by
  simp [premium, hg]

@[simp] theorem map_comp (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (r : Q →* R) (hr : Function.Surjective r) :
    (M.map q hq).map r hr = M.map (r.comp q) (hr.comp hq) := rfl

/-- Exact pointwise cost decomposition for a tower of two forgetful maps. -/
theorem premium_tower (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (r : Q →* R) (hr : Function.Surjective r) (g : G) :
    M.premium (r.comp q) (hr.comp hq) g =
      M.premium q hq g + (M.map q hq).premium r hr (q g) := by
  have h1 := M.quotient_wordLength_le q hq g
  have h2 := (M.map q hq).quotient_wordLength_le r hr (q g)
  simp only [map_comp] at h2
  simp only [premium, map_comp, MonoidHom.comp_apply]
  omega

section Finite

variable [Fintype G]

/-- The radius of the kernel in the ambient generating alphabet. -/
noncomputable def kernelRadius (M : GeneratingAlphabet A G) (q : G →* Q) : ℕ := by
  classical
  exact (Finset.univ.filter fun g => q g = 1).sup M.wordLength

noncomputable def maximumPremium (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) : ℕ :=
  Finset.univ.sup (M.premium q hq)

theorem wordLength_le_kernelRadius (M : GeneratingAlphabet A G) (q : G →* Q)
    {g : G} (hg : q g = 1) : M.wordLength g ≤ M.kernelRadius q := by
  classical
  exact Finset.le_sup (f := M.wordLength) (by simp [hg])

theorem kernelRadius_attained (M : GeneratingAlphabet A G) (q : G →* Q) :
    ∃ g : G, q g = 1 ∧ M.wordLength g = M.kernelRadius q := by
  classical
  have hne : (Finset.univ.filter fun g : G => q g = 1).Nonempty :=
    ⟨1, by simp⟩
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup _ hne M.wordLength
  exact ⟨g, (Finset.mem_filter.mp hg).2, heq.symm⟩

theorem premium_le_kernelRadius (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) (g : G) : M.premium q hq g ≤ M.kernelRadius q := by
  obtain ⟨u, hu, hlu, _⟩ := M.fibre_minimum_attained q hq (q g)
  have hk : q (u⁻¹ * g) = 1 := by simp [hu]
  have hr := M.wordLength_le_kernelRadius q hk
  have hmul := M.wordLength_mul_le u (u⁻¹ * g)
  simp only [mul_inv_cancel_left, hlu] at hmul
  simp only [premium]
  omega

/-- Classical kernel-radius identity, with both maxima genuinely attained. -/
theorem maximumPremium_eq_kernelRadius (M : GeneratingAlphabet A G) (q : G →* Q)
    (hq : Function.Surjective q) : M.maximumPremium q hq = M.kernelRadius q := by
  apply Nat.le_antisymm
  · exact Finset.sup_le fun g _ => M.premium_le_kernelRadius q hq g
  · obtain ⟨g, hg, heq⟩ := M.kernelRadius_attained q
    have h := Finset.le_sup (s := Finset.univ) (f := M.premium q hq)
      (Finset.mem_univ g)
    simpa [maximumPremium, M.premium_of_mem_kernel q hq hg, heq] using h

theorem maximumPremium_attained_in_kernel (M : GeneratingAlphabet A G)
    (q : G →* Q) (hq : Function.Surjective q) :
    ∃ g : G, q g = 1 ∧ M.premium q hq g = M.maximumPremium q hq := by
  obtain ⟨g, hg, heq⟩ := M.kernelRadius_attained q
  refine ⟨g, hg, ?_⟩
  rw [M.premium_of_mem_kernel q hq hg, heq, M.maximumPremium_eq_kernelRadius q hq]

end Finite
end QMSG.GeneratingAlphabet
