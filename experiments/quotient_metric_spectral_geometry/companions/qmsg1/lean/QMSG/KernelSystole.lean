import QMSG.QuotientCost

namespace QMSG.GeneratingAlphabet

variable {A G H : Type*} [Group G] [Group H]

/-- There is a nonidentity source element forgotten by the quotient. -/
def HasNontrivialKernel (q : G →* H) : Prop :=
  ∃ g, q g = 1 ∧ g ≠ 1

private theorem kernel_cost_exists (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) :
    ∃ n, ∃ g, q g = 1 ∧ g ≠ 1 ∧ M.wordLength g = n := by
  obtain ⟨g, hg, hn⟩ := hK
  exact ⟨M.wordLength g, g, hg, hn, rfl⟩

/-- The least ambient length of a nonidentity element in the kernel. -/
noncomputable def kernelSystole (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) : ℕ := by
  classical
  exact Nat.find (kernel_cost_exists M q hK)

theorem kernelSystole_attained (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) :
    ∃ g, q g = 1 ∧ g ≠ 1 ∧ M.wordLength g = M.kernelSystole q hK := by
  classical
  exact Nat.find_spec (kernel_cost_exists M q hK)

theorem kernelSystole_le (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) {g : G} (hg : q g = 1) (hn : g ≠ 1) :
    M.kernelSystole q hK ≤ M.wordLength g := by
  classical
  exact Nat.find_min' (kernel_cost_exists M q hK) ⟨g, hg, hn, rfl⟩

theorem kernelSystole_pos (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) : 0 < M.kernelSystole q hK := by
  obtain ⟨g, _, hn, hl⟩ := M.kernelSystole_attained q hK
  rw [← hl]
  exact Nat.pos_of_ne_zero (hn ∘ (M.wordLength_eq_zero_iff g).mp)

theorem kernelSystole_le_kernelRadius [Fintype G] (M : GeneratingAlphabet A G)
    (q : G →* H) (hK : HasNontrivialKernel q) :
    M.kernelSystole q hK ≤ M.kernelRadius q := by
  obtain ⟨g, hg, _, hl⟩ := M.kernelSystole_attained q hK
  rw [← hl]
  exact M.wordLength_le_kernelRadius q hg

theorem kernel_word_eq_one_of_length_lt (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) {w : List A} (hw : q (M.value w) = 1)
    (hlt : w.length < M.kernelSystole q hK) : M.value w = 1 := by
  by_contra hn
  exact (not_le_of_gt hlt) ((M.kernelSystole_le q hK hw hn).trans (M.wordLength_le rfl))

def metricBall (M : GeneratingAlphabet A G) (r : ℕ) : Set G :=
  {g | M.wordLength g ≤ r}

theorem injOn_metricBall_iff (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) (r : ℕ) :
    Set.InjOn q (M.metricBall r) ↔ 2 * r < M.kernelSystole q hK := by
  constructor
  · intro hinj
    by_contra hshort
    obtain ⟨g, hg, hn, hs⟩ := M.kernelSystole_attained q hK
    obtain ⟨w, hw, hl⟩ := M.wordLength_attained g
    let a := w.take r
    let b := w.drop r
    have hab : M.value a * M.value b = g := by
      rw [← M.value_append]
      simpa only [a, b, List.take_append_drop] using hw
    have ha : (M.value a)⁻¹ ∈ M.metricBall r := by
      change M.wordLength (M.value a)⁻¹ ≤ r
      rw [M.wordLength_inv]
      exact (M.wordLength_le rfl).trans (by simp [a, List.length_take])
    have hb : M.value b ∈ M.metricBall r := by
      have hbl : b.length ≤ r := by
        simp only [b, List.length_drop]
        omega
      exact (M.wordLength_le rfl).trans hbl
    have hprod : q (M.value a) * q (M.value b) = 1 := by rw [← map_mul, hab, hg]
    have he : q (M.value a)⁻¹ = q (M.value b) := by
      rw [map_inv]
      calc
        _ = (q (M.value a))⁻¹ * (q (M.value a) * q (M.value b)) := by rw [hprod, mul_one]
        _ = _ := inv_mul_cancel_left _ _
    have hsame := hinj ha hb he
    apply hn
    rw [← hab, ← hsame, mul_inv_cancel]
  · intro hshort u hu v hv he
    by_contra hn
    have hk : q (u⁻¹ * v) = 1 := by simp [he]
    have hne : u⁻¹ * v ≠ 1 := fun h => hn (inv_mul_eq_one.mp h)
    have hs := M.kernelSystole_le q hK hk hne
    have ht := M.wordLength_mul_le u⁻¹ v
    rw [M.wordLength_inv] at ht
    change M.wordLength u ≤ r at hu
    change M.wordLength v ≤ r at hv
    omega

theorem injOn_metricBall_radius_isGreatest (M : GeneratingAlphabet A G) (q : G →* H)
    (hK : HasNontrivialKernel q) :
    IsGreatest {r : ℕ | Set.InjOn q (M.metricBall r)} ((M.kernelSystole q hK - 1) / 2) := by
  have hs := M.kernelSystole_pos q hK
  constructor
  · apply (M.injOn_metricBall_iff q hK _).mpr
    omega
  · intro r hr
    have h := (M.injOn_metricBall_iff q hK r).mp hr
    omega

end QMSG.GeneratingAlphabet
