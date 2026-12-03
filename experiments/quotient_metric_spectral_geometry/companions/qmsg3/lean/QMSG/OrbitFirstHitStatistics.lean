import QMSG.OrbitCountResolution
import QMSG.KernelMidpointMultiplicity

namespace QMSG.FirstHitStatistics

open scoped BigOperators

variable {X : Type*}

noncomputable def positiveSupport (O : Finset X) (a : X → ℤ) : Finset X :=
  O.filter fun g => 0 < a g

def mass (O : Finset X) (a : X → ℤ) : ℤ := ∑ g ∈ O, a g
def squareMass (O : Finset X) (a : X → ℤ) : ℤ := ∑ g ∈ O, a g ^ 2

def dispersion (O : Finset X) (a : X → ℤ) : ℤ :=
  (O.card : ℤ) * squareMass O a - mass O a ^ 2

theorem twice_dispersion (O : Finset X) (a : X → ℤ) :
    2 * dispersion O a = ∑ g ∈ O, ∑ h ∈ O, (a g - a h) ^ 2 := by
  have hs (g : X) :
      (∑ h ∈ O, (a g - a h) ^ 2) =
        (O.card : ℤ) * a g ^ 2 - (2 * a g) * mass O a + squareMass O a := by
    simp only [mass, squareMass, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
  simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ g ∈ O, 2 * a g * mass O a) = 2 * mass O a * mass O a by
    rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl]
  simp only [Finset.sum_const, nsmul_eq_mul, mass, squareMass, dispersion]
  ring

theorem dispersion_nonneg (O : Finset X) (a : X → ℤ) : 0 ≤ dispersion O a := by
  have he := twice_dispersion O a
  have hs : 0 ≤ ∑ g ∈ O, ∑ h ∈ O, (a g - a h) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  omega

theorem dispersion_eq_zero_iff (O : Finset X) (a : X → ℤ) :
    dispersion O a = 0 ↔ ∀ g ∈ O, ∀ h ∈ O, a g = a h := by
  constructor
  · intro hzero
    have he := twice_dispersion O a
    rw [hzero, mul_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      at he
    intro g hg h hh
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 (he g hg) h hh
    rw [pow_two, mul_eq_zero] at hi
    exact sub_eq_zero.mp (hi.elim id id)
  · intro hc
    have he := twice_dispersion O a
    have hz : (∑ g ∈ O, ∑ h ∈ O, (a g - a h) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      apply Finset.sum_eq_zero
      intro h hh
      simp [hc g hg h hh]
    omega

theorem positiveSupport_subset (O : Finset X) (a : X → ℤ) : positiveSupport O a ⊆ O :=
  Finset.filter_subset _ _

private theorem support_sums (O : Finset X) (a : X → ℤ) (ha : ∀ g ∈ O, 0 ≤ a g) :
    mass (positiveSupport O a) a = mass O a ∧ squareMass (positiveSupport O a) a = squareMass O a := by
  have hzero g (hg : g ∈ O) (hn : g ∉ positiveSupport O a) : a g = 0 := by
    have h := ha g hg
    simp only [positiveSupport, Finset.mem_filter, hg, true_and, not_lt] at hn
    omega
  exact ⟨Finset.sum_subset (positiveSupport_subset O a) hzero,
    Finset.sum_subset (positiveSupport_subset O a) (fun g hg hn => by simp [hzero g hg hn])⟩

theorem dispersion_firstHit_split (O : Finset X) (a : X → ℤ) (ha : ∀ g ∈ O, 0 ≤ a g) :
    dispersion O a =
      ((O.card : ℤ) - (positiveSupport O a).card) * squareMass O a +
      dispersion (positiveSupport O a) a := by
  obtain ⟨hs, hq⟩ := support_sums O a ha
  unfold dispersion
  rw [hs, hq]
  ring

theorem firstHit_cover_bounds (O : Finset X) (a : X → ℤ) (ha : ∀ g ∈ O, 0 ≤ a g) :
    mass O a ^ 2 ≤ ((positiveSupport O a).card : ℤ) * squareMass O a ∧
      ((positiveSupport O a).card : ℤ) ≤ mass O a := by
  obtain ⟨hs, hq⟩ := support_sums O a ha
  have he := dispersion_nonneg (positiveSupport O a) a
  unfold dispersion at he
  rw [hs, hq] at he
  refine ⟨by omega, ?_⟩
  rw [← hs]
  calc
    ((positiveSupport O a).card : ℤ) = ∑ _ ∈ positiveSupport O a, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun g hg => by
      have hp := (Finset.mem_filter.mp hg).2
      omega

theorem not_full_support_of_mass_lt (O : Finset X) (a : X → ℤ) (ha : ∀ g ∈ O, 0 ≤ a g)
    (h : mass O a < O.card) : positiveSupport O a ≠ O := by
  intro he
  have hc := (firstHit_cover_bounds O a ha).2
  rw [he] at hc
  omega

theorem full_support_of_sq_mass_gt (O : Finset X) (a : X → ℤ) (ha : ∀ g ∈ O, 0 ≤ a g)
    (h : ((O.card : ℤ) - 1) * squareMass O a < mass O a ^ 2) : positiveSupport O a = O := by
  by_contra hne
  have hn := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨positiveSupport_subset O a, hne⟩)
  have hle : ((positiveSupport O a).card : ℤ) ≤ (O.card : ℤ) - 1 := by omega
  have hQ : 0 ≤ squareMass O a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (not_lt_of_ge ((firstHit_cover_bounds O a ha).1.trans (mul_le_mul_of_nonneg_right hle hQ))) h

theorem dispersion_zero_iff_full_uniform (O : Finset X) (a : X → ℤ)
    (hp : ∃ g ∈ O, 0 < a g) :
    dispersion O a = 0 ↔
      positiveSupport O a = O ∧
      ∀ g ∈ positiveSupport O a, ∀ h ∈ positiveSupport O a, a g = a h := by
  rw [dispersion_eq_zero_iff]
  constructor
  · intro hc
    obtain ⟨g, hg, hpos⟩ := hp
    have he : positiveSupport O a = O := by
      apply Finset.Subset.antisymm (positiveSupport_subset O a)
      intro h hh
      exact Finset.mem_filter.mpr ⟨hh, by rw [hc h hh g hg]; exact hpos⟩
    exact ⟨he, by simpa only [he] using hc⟩
  · rintro ⟨he, hc⟩
    simpa only [he] using hc

end QMSG.FirstHitStatistics

namespace QMSG.MarkedWalk

open FirstHitStatistics

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

private theorem firstHit_le_wordLength (M : GeneratingAlphabet A G)
    (h : G) {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L)
    {g : G} (hg : g ∈ conjugateFinset h) : L ≤ M.wordLength g := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hg
  obtain ⟨w, hw, hl⟩ := M.wordLength_attained g
  exact hL.2 ((twistedCountTrace_pos_iff _ _ _).2 ⟨x, w, hl, hw.trans hx.symm⟩)

/-- At the first hit of the orbit, positive entries are precisely the
members attaining the orbit minimum, and count their geodesics. -/
theorem firstHit_count_pos_iff_wordLength_eq (M : GeneratingAlphabet A G)
    (h : G) {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L)
    {g : G} (hg : g ∈ conjugateFinset h) :
    0 < count M.letter L 1 g ↔ M.wordLength g = L := by
  constructor
  · intro hp
    obtain ⟨v, hv, hval⟩ := (count_pos_iff _ _ _ _).1 hp
    rw [one_mul] at hval
    exact le_antisymm ((M.wordLength_le hval).trans_eq hv) (firstHit_le_wordLength M h hL hg)
  · intro he
    obtain ⟨w, hw, hl⟩ := M.wordLength_attained g
    exact (count_pos_iff _ _ _ _).2 ⟨w, hl.trans he, by rw [one_mul]; exact hw⟩

theorem firstHit_mass_lt_size_certifies_distance_loss (M : GeneratingAlphabet A G)
    (h : G) {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L)
    (hsmall : mass (conjugateFinset h) (count M.letter L 1) < (conjugateFinset h).card) :
    ∃ g ∈ conjugateFinset h, L < M.wordLength g := by
  let O := conjugateFinset h
  let a := count M.letter L 1
  have ha : ∀ g ∈ O, 0 ≤ a g := by
    intro g _
    unfold a count
    positivity
  by_contra! hn
  apply not_full_support_of_mass_lt O a ha hsmall
  apply Finset.Subset.antisymm (positiveSupport_subset O a)
  intro g hg
  exact Finset.mem_filter.mpr ⟨hg, (firstHit_count_pos_iff_wordLength_eq M h hL hg).2
    (le_antisymm (hn g hg) (firstHit_le_wordLength M h hL hg))⟩

/-- Two orbit aggregates can certify multiplicity loss even when they
leave the named endpoint counts unrecovered. -/
theorem firstHit_two_moments_certify_multiplicity_loss (M : GeneratingAlphabet A G)
    (h : G) {L : ℕ} (hL : IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} L)
    (hfull : ((conjugateFinset h).card - (1 : ℤ)) * squareMass (conjugateFinset h)
      (count M.letter L 1) < mass (conjugateFinset h) (count M.letter L 1) ^ 2)
    (hvar : 0 < dispersion (conjugateFinset h) (count M.letter L 1)) :
    (∀ g ∈ conjugateFinset h, M.wordLength g = L) ∧
      ∃ g ∈ conjugateFinset h, ∃ k ∈ conjugateFinset h, geodesicCount M g ≠ geodesicCount M k := by
  let O := conjugateFinset h
  let a := count M.letter L 1
  have ha : ∀ g ∈ O, 0 ≤ a g := by
    intro g _
    unfold a count
    positivity
  have he := full_support_of_sq_mass_gt O a ha hfull
  have hcost : ∀ g ∈ O, M.wordLength g = L := by
    intro g hg
    have hmem : g ∈ positiveSupport O a := by rwa [he]
    exact (firstHit_count_pos_iff_wordLength_eq M h hL hg).1 (Finset.mem_filter.mp hmem).2
  refine ⟨hcost, ?_⟩
  by_contra! hc
  have hv : dispersion O a = 0 := (dispersion_eq_zero_iff O a).2 (by
    intro g hg k hk
    have hi := hc g hg k hk
    simpa only [geodesicCount, hcost g hg, hcost k hk] using hi)
  exact (ne_of_gt hvar) hv

end QMSG.MarkedWalk
