import QMSG.FibreCostSeparation

namespace QMSG.GeneratingAlphabet

variable {A G H : Type*} [Group G] [Group H]

private theorem other_lift_cost_exists (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) (u : G) :
    ∃ n, ∃ g, q g = q u ∧ g ≠ u ∧ M.wordLength g = n := by
  obtain ⟨h, hh, hn⟩ := hK
  refine ⟨M.wordLength (u * h), u * h, by simp [hh], ?_, rfl⟩
  intro he
  exact hn (mul_left_cancel (he.trans (mul_one u).symm))

/-- The shortest cost of a lift other than the specified representative. -/
noncomputable def secondLiftCost (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) (u : G) : ℕ := by
  classical
  exact Nat.find (other_lift_cost_exists M q hK u)

theorem secondLiftCost_attained (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) (u : G) :
    ∃ g, q g = q u ∧ g ≠ u ∧ M.wordLength g = M.secondLiftCost q hK u := by
  classical
  exact Nat.find_spec (other_lift_cost_exists M q hK u)

theorem secondLiftCost_le (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) {u g : G} (hg : q g = q u) (hne : g ≠ u) :
    M.secondLiftCost q hK u ≤ M.wordLength g := by
  classical
  exact Nat.find_min' (other_lift_cost_exists M q hK u) ⟨g, hg, hne, rfl⟩

/-- When the representative is shortest, this is the second lift's premium. -/
noncomputable def secondLiftPremium (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q) (u : G) : ℕ :=
  M.secondLiftCost q hK u - (M.map q hq).wordLength (q u)

theorem secondLiftCost_eq_quotient_add_premium (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q) (u : G) :
    M.secondLiftCost q hK u =
      (M.map q hq).wordLength (q u) + M.secondLiftPremium q hq hK u := by
  obtain ⟨g, hg, _, hl⟩ := M.secondLiftCost_attained q hK u
  have h := M.quotient_wordLength_le q hq g
  rw [hg, hl] at h
  unfold secondLiftPremium
  omega

theorem secondLiftPremium_eq_zero_of_distinct_shortest (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q) {u v : G}
    (hv : q v = q u) (hne : v ≠ u) (hvmin : M.wordLength v = (M.map q hq).wordLength (q v)) :
    M.secondLiftPremium q hq hK u = 0 := by
  have h := M.secondLiftCost_le q hK hv hne
  rw [hvmin, hv] at h
  exact Nat.sub_eq_zero_of_le h

theorem secondLiftPremium_eq_of_shortest (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q) {u v : G}
    (h : q u = q v) (hu : M.wordLength u = (M.map q hq).wordLength (q u))
    (hv : M.wordLength v = (M.map q hq).wordLength (q v)) :
    M.secondLiftPremium q hq hK u = M.secondLiftPremium q hq hK v := by
  by_cases he : u = v
  · rw [he]
  · rw [M.secondLiftPremium_eq_zero_of_distinct_shortest q hq hK h.symm (Ne.symm he) hv,
      M.secondLiftPremium_eq_zero_of_distinct_shortest q hq hK h he hu]

theorem secondLiftPremium_ge_systole_gap (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q) (u : G)
    (hu : M.wordLength u = (M.map q hq).wordLength (q u)) :
    M.kernelSystole q hK - 2 * (M.map q hq).wordLength (q u) ≤ M.secondLiftPremium q hq hK u := by
  obtain ⟨g, hg, hn, hl⟩ := M.secondLiftCost_attained q hK u
  have h := M.lift_premium_ge_systole_sub_twice_distance q hq hK rfl hg hn hu
  simpa only [premium, secondLiftPremium, hg, hl] using h

/-- Cutting an attaining kernel word produces two distinct lifts in the same
fibre, with the quotient and both source lengths pinned down. -/
theorem half_systole_layer_witness (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    (r : ℕ) (hr : 2 * r ≤ M.kernelSystole q hK) :
    ∃ u v : G, q v = q u ∧ v ≠ u ∧ (M.map q hq).wordLength (q u) = r ∧
      M.wordLength u = r ∧ M.wordLength v = M.kernelSystole q hK - r := by
  obtain ⟨g, hg, hn, hσ⟩ := M.kernelSystole_attained q hK
  obtain ⟨w, hw, hlen⟩ := M.wordLength_attained g
  let a := w.take r
  let b := w.drop r
  have ha : a.length = r := by
    simp only [a, List.length_take]
    omega
  have hb : b.length = M.kernelSystole q hK - r := by
    simp only [b, List.length_drop, hlen, hσ]
  have hab : M.value a * M.value b = g := by
    rw [← M.value_append]
    simpa only [a, b, List.take_append_drop] using hw
  have hprod := M.wordLength_mul_le (M.value a) (M.value b)
  rw [hab, hσ] at hprod
  have hla := M.wordLength_le (w := a) rfl
  have hlb := M.wordLength_le (w := b) rfl
  let u := (M.value a)⁻¹
  let v := M.value b
  have hlu : M.wordLength u = r := by
    dsimp only [u]
    rw [M.wordLength_inv]
    omega
  have hlv : M.wordLength v = M.kernelSystole q hK - r := by
    dsimp only [v]
    omega
  have huv : u⁻¹ * v = g := by simpa only [u, v, inv_inv] using hab
  have he : q v = q u :=
    (inv_mul_eq_one.mp (show (q u)⁻¹ * q v = 1 by rw [← map_inv, ← map_mul, huv, hg])).symm
  have hne : v ≠ u := by
    intro hv
    exact hn (huv.symm.trans (by rw [hv, inv_mul_cancel]))
  refine ⟨u, v, he, hne, ?_, hlu, hlv⟩
  have hle := M.quotient_wordLength_le q hq u
  rw [hlu] at hle
  apply le_antisymm hle
  by_contra! hshort
  obtain ⟨z, hz, hlz, _⟩ := M.fibre_minimum_attained q hq (q u)
  have hne' : u ≠ z := by
    intro hh
    rw [← hh, hlu] at hlz
    omega
  have hlo := M.kernelSystole_le_lift_lengths q hK hz.symm hne'
  omega

theorem sharp_secondLiftPremium_at_distance (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    (r : ℕ) (hr : 2 * r ≤ M.kernelSystole q hK) :
    IsLeast {b | ∃ u : G, (M.map q hq).wordLength (q u) = r ∧ M.wordLength u = r ∧
      M.secondLiftPremium q hq hK u = b} (M.kernelSystole q hK - 2 * r) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, he, hne, hyr, hu, hv⟩ := M.half_systole_layer_witness q hq hK r hr
    have hlo := M.secondLiftPremium_ge_systole_gap q hq hK u (hu.trans hyr.symm)
    have hhi := M.secondLiftCost_le q hK he hne
    refine ⟨u, hyr, hu, ?_⟩
    rw [hyr] at hlo
    unfold secondLiftPremium at *
    omega
  · rintro _ ⟨u, hyr, hu, rfl⟩
    simpa only [hyr] using M.secondLiftPremium_ge_systole_gap q hq hK u (hu.trans hyr.symm)

theorem even_systole_two_shortest_lifts (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    (r : ℕ) (heven : M.kernelSystole q hK = 2 * r) :
    ∃ u v : G, q v = q u ∧ v ≠ u ∧ (M.map q hq).wordLength (q u) = r ∧
      M.wordLength u = r ∧ M.wordLength v = r := by
  obtain ⟨u, v, he, hn, hqdist, hu, hv⟩ :=
    M.half_systole_layer_witness q hq hK r heven.ge
  exact ⟨u, v, he, hn, hqdist, hu, by omega⟩

theorem odd_systole_one_step_second_lift (M : GeneratingAlphabet A G)
    (q : G →* H) (hq : Function.Surjective q) (hK : HasNontrivialKernel q)
    (r : ℕ) (hodd : M.kernelSystole q hK = 2 * r + 1) :
    ∃ u : G, (M.map q hq).wordLength (q u) = r ∧ M.wordLength u = r ∧
      M.secondLiftPremium q hq hK u = 1 ∧
      ∀ v : G, q v = q u → M.wordLength v = r → v = u := by
  obtain ⟨u, hy, hu, hp⟩ := (M.sharp_secondLiftPremium_at_distance q hq hK r (by omega)).1
  refine ⟨u, hy, hu, by omega, ?_⟩
  intro v hqv hv
  by_contra hvu
  have hlo := M.kernelSystole_le_lift_lengths q hK hqv hvu
  omega

end QMSG.GeneratingAlphabet
