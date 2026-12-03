import QMSG.AdjointOrbitDetection

namespace QMSG.MarkedWalk

attribute [local instance] Classical.decEq

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

/-- Every conjugate appears once, rather than once per conjugator. -/
noncomputable def conjugateFinset (h : G) : Finset G := by
  classical
  exact Finset.univ.image fun x => x⁻¹ * h * x

noncomputable def centralizerSize (h : G) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : G => x⁻¹ * h * x = h).card

theorem centralizerSize_pos (h : G) : 0 < centralizerSize h := by
  classical
  exact Finset.card_pos.mpr ⟨1, by simp⟩

private theorem card_conjugator_fibre (h z : G) (hz : z ∈ conjugateFinset h) :
    (Finset.univ.filter fun x : G => x⁻¹ * h * x = z).card = centralizerSize h := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hz
  subst z
  unfold centralizerSize
  have hcancel (x : G) :
      (x * s⁻¹)⁻¹ * h * (x * s⁻¹) = s * (x⁻¹ * h * x) * s⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  apply Finset.card_bijective (fun x : G => x * s⁻¹) (Equiv.mulRight s⁻¹).bijective
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcancel]
  constructor
  · intro hx
    rw [hx]
    simp [mul_assoc]
  · intro hx
    have he := congrArg (fun y : G => s⁻¹ * y * s) hx
    simpa [mul_assoc] using he

/-- The number of conjugators contributing to each term is the positive
centralizer size. This applies to arbitrary functions, before specifying
an observation family or imposing marked symmetries. -/
theorem conjugate_sum_eq_centralizer_mul (f : G → ℤ) (h : G) :
    (∑ x : G, f (x⁻¹ * h * x)) =
      (centralizerSize h : ℤ) * ∑ z ∈ conjugateFinset h, f z := by
  classical
  have hmap (x : G) (_ : x ∈ Finset.univ) : x⁻¹ * h * x ∈ conjugateFinset h :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to' hmap f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_const, nsmul_eq_mul, card_conjugator_fibre h z hz]

theorem twistedCountTrace_eq_centralizer_mul_orbitSum (label : A → G) (L : ℕ) (h : G) :
    twistedCountTrace label L h =
      (centralizerSize h : ℤ) * ∑ z ∈ conjugateFinset h, count label L 1 z :=
  (twistedCountTrace_eq_conjugate_sum label L h).trans
    (conjugate_sum_eq_centralizer_mul (count label L 1) h)

/-- At a fixed named group and target, two marked systems give the
same twisted trace precisely when their orbit sums agree. -/
theorem twistedCountTrace_eq_iff_orbitSum_eq {B : Type*} [Fintype B]
    (f : A → G) (g : B → G) (L : ℕ) (h : G) :
    twistedCountTrace f L h = twistedCountTrace g L h ↔
      (∑ z ∈ conjugateFinset h, count f L 1 z) = ∑ z ∈ conjugateFinset h, count g L 1 z := by
  rw [twistedCountTrace_eq_centralizer_mul_orbitSum, twistedCountTrace_eq_centralizer_mul_orbitSum]
  have hne : (centralizerSize h : ℤ) ≠ 0 := by exact_mod_cast (centralizerSize_pos h).ne'
  exact mul_right_inj' hne

/-- Only the first hitting ball matters for testing whether an orbit
has a cost split. A count can be positive before the entire orbit is hit. -/
theorem conjugate_cost_constant_iff_first_trace_ball_full (M : GeneratingAlphabet A G)
    (h : G) {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L) :
    (∀ a ∈ conjugateFinset h, ∀ b ∈ conjugateFinset h, M.wordLength a = M.wordLength b) ↔
      ∀ a ∈ conjugateFinset h, M.wordLength a ≤ L := by
  classical
  have hmin (a : G) (ha : a ∈ conjugateFinset h) : L ≤ M.wordLength a := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, hlen⟩ := M.wordLength_attained a
    exact hL.2 ((twistedCountTrace_pos_iff _ _ _).2 ⟨s, w, hlen, hw.trans hs.symm⟩)
  constructor
  · intro hc a ha
    obtain ⟨s, w, hlen, hw⟩ := (twistedCountTrace_pos_iff _ _ _).1 hL.1
    have hs : s⁻¹ * h * s ∈ conjugateFinset h :=
      Finset.mem_image_of_mem _ (Finset.mem_univ s)
    rw [hc a ha _ hs]
    exact (M.wordLength_le hw).trans_eq hlen
  · intro hc a ha b hb
    rw [le_antisymm (hc a ha) (hmin a ha), le_antisymm (hc b hb) (hmin b hb)]

end QMSG.MarkedWalk
