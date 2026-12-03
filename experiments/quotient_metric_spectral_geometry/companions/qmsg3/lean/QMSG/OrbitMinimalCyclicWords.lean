import QMSG.OrbitFirstHitStatistics

namespace QMSG.MarkedWalk

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

def OrbitHitWord (M : GeneratingAlphabet A G) (h : G) (L : ℕ) (w : List A) : Prop :=
  w.length = L ∧ M.value w ∈ conjugateFinset h

omit [Fintype A] in
/-- A cut changes the value by conjugating with the prefix. The
length and the orbit are unchanged even for words of short period. -/
theorem orbitHitWord_rotate (M : GeneratingAlphabet A G) {h : G} {L : ℕ} {u v : List A}
    (hw : OrbitHitWord M h L (u ++ v)) : OrbitHitWord M h L (v ++ u) := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hw.2
  refine ⟨by simpa [List.length_append, Nat.add_comm] using hw.1, ?_⟩
  refine Finset.mem_image.mpr ⟨x * M.value u, Finset.mem_univ _, ?_⟩
  calc
    _ = (M.value u)⁻¹ * (x⁻¹ * h * x) * M.value u := by simp [mul_inv_rev, mul_assoc]
    _ = _ := by rw [hx]; simp

theorem orbitHitWord_geodesic (M : GeneratingAlphabet A G) (h : G)
    {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L)
    {w : List A} (hw : OrbitHitWord M h L w) : M.wordLength (M.value w) = L := by
  apply (firstHit_count_pos_iff_wordLength_eq M h hL hw.2).1
  apply (count_pos_iff _ _ _ _).2
  exact ⟨w, hw.1, by rw [one_mul]; rfl⟩

/-- Apply this to every rotation to disallow adjacent inverse values
including across the original end-to-start boundary. -/
theorem orbitFirstHit_no_adjacent_inverse (M : GeneratingAlphabet A G) (h : G)
    {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L)
    {u v : List A} {a b : A} (hw : OrbitHitWord M h L (u ++ a :: b :: v)) :
    M.letter a * M.letter b ≠ 1 := by
  intro he
  have hval : M.value (u ++ v) = M.value (u ++ a :: b :: v) := by
    simp only [M.value_append, M.value_cons]
    rw [← mul_assoc (M.letter a) (M.letter b) (M.value v), he, one_mul]
  have hcost := (M.wordLength_le hval)
  rw [orbitHitWord_geodesic M h hL hw] at hcost
  have hlen := hw.1
  simp only [List.length_append, List.length_cons] at hcost hlen
  omega

/-- The first-hit ball on an orbit is the union of the visits of all
first-hit words at all cuts. Grouping cuts by cyclic class does not
change this set and needs no freeness assumption. -/
theorem orbitFirstHit_ball_eq_cyclic_visits (M : GeneratingAlphabet A G) (h : G)
    {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L) :
    {g : G | g ∈ conjugateFinset h ∧ M.wordLength g ≤ L} =
      {g : G | ∃ u v : List A, OrbitHitWord M h L (u ++ v) ∧ M.value (v ++ u) = g} := by
  classical
  ext g
  constructor
  · rintro ⟨hg, hle⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hg
    obtain ⟨w, hw, hl⟩ := M.wordLength_attained g
    have hmin := hL.2 ((twistedCountTrace_pos_iff _ _ _).2 ⟨x, w, hl, hw.trans hx.symm⟩)
    have hf : OrbitHitWord M h L w := ⟨hl.trans (le_antisymm hle hmin), hw ▸ hg⟩
    exact ⟨[], w, by simpa using hf, by simpa using hw⟩
  · rintro ⟨u, v, hw, rfl⟩
    have hv := orbitHitWord_rotate M hw
    exact ⟨hv.2, (orbitHitWord_geodesic M h hL hv).le⟩

end QMSG.MarkedWalk
