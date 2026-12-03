import QMSG.KernelSystole

namespace QMSG.GeneratingAlphabet

variable {A G H : Type*} [Group G] [Group H]

/-- Distinct lifts in one fibre cannot both be closer than the systole
allows. This uses the actual difference of the source elements. -/
theorem kernelSystole_le_lift_lengths (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) {u g : G} (hqeq : q u = q g) (hne : u ≠ g) :
    M.kernelSystole q hK ≤ M.wordLength u + M.wordLength g := by
  have hk : q (u⁻¹ * g) = 1 := by simp [hqeq]
  have hn : u⁻¹ * g ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  have hlen := M.wordLength_mul_le u⁻¹ g
  rw [M.wordLength_inv] at hlen
  exact (M.kernelSystole_le q hK hk hn).trans hlen

theorem lift_premium_ge_systole_sub_twice_distance (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    {y : H} {u g : G} (hu : q u = y) (hg : q g = y) (hne : g ≠ u)
    (hmin : M.wordLength u = (M.map q hq).wordLength y) :
    M.kernelSystole q hK - 2 * (M.map q hq).wordLength y ≤ M.premium q hq g := by
  have h := M.kernelSystole_le_lift_lengths q hK (hu.trans hg.symm) hne.symm
  simp only [premium, hmin, hg] at *
  omega

/-- A low-cost fibre sublevel contains precisely the selected shortest lift. -/
theorem fibre_sublevel_eq_singleton (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    {y : H} {u : G} (hu : q u = y)
    (hmin : M.wordLength u = (M.map q hq).wordLength y)
    (r : ℕ) (hr : 2 * (M.map q hq).wordLength y + r < M.kernelSystole q hK) :
    {g : G | q g = y ∧ M.premium q hq g ≤ r} = ({u} : Set G) := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hg, hp⟩
    by_contra hne
    have hlo := M.lift_premium_ge_systole_sub_twice_distance q hq hK hu hg hne hmin
    omega
  · rintro rfl
    simp [hu, premium, hmin]

theorem unique_shortest_lift_of_twice_distance_lt_systole (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    (y : H) (hy : 2 * (M.map q hq).wordLength y < M.kernelSystole q hK) :
    ∃! u : G, q u = y ∧ M.wordLength u = (M.map q hq).wordLength y := by
  obtain ⟨u, hu, hmin, _⟩ := M.fibre_minimum_attained q hq y
  refine ⟨u, ⟨hu, hmin⟩, ?_⟩
  rintro g ⟨hg, hgmin⟩
  have hs := M.fibre_sublevel_eq_singleton q hq hK hu hmin 0 (by simpa using hy)
  have hp : g ∈ {g : G | q g = y ∧ M.premium q hq g ≤ 0} := by
    simp [hg, premium, hgmin]
  simpa only [hs, Set.mem_singleton_iff] using hp

/-- The cumulative premium count on one quotient fibre. -/
noncomputable def fibrePremiumCount [Fintype G] (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (y : H) (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun g => q g = y ∧ M.premium q hq g ≤ r).card

theorem fibrePremiumCount_eq_one [Fintype G] (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    (y : H) (r : ℕ) (hr : 2 * (M.map q hq).wordLength y + r < M.kernelSystole q hK) :
    M.fibrePremiumCount q hq y r = 1 := by
  classical
  obtain ⟨u, hu, hmin, _⟩ := M.fibre_minimum_attained q hq y
  have hs := M.fibre_sublevel_eq_singleton q hq hK hu hmin r hr
  have hf : (Finset.univ.filter fun g : G => q g = y ∧ M.premium q hq g ≤ r) = {u} := by
    ext g
    have he := Set.ext_iff.mp hs g
    simpa using he
  simp [fibrePremiumCount, hf]

end QMSG.GeneratingAlphabet
