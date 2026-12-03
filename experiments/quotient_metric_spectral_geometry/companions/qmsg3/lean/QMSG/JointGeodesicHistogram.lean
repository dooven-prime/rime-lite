import QMSG.SymmetryReducedMoments
import QMSG.KernelMidpointMultiplicity
import QMSG.DiagonalPowerTrace

namespace QMSG.OrbitMoments

open scoped BigOperators

variable {I : Type*} [Fintype I]

def encodePair (b : ℤ) (p : ℤ × ℤ) : ℤ := p.1 + p.2 * b
def decodePair (b z : ℤ) : ℤ × ℤ := (z % b, z / b)

theorem decodePair_encodePair (b : ℤ) (hb : 0 < b) (p : ℤ × ℤ)
    (h0 : 0 ≤ p.1) (h1 : p.1 < b) : decodePair b (encodePair b p) = p := by
  apply Prod.ext
  · simp [decodePair, encodePair, Int.emod_eq_of_lt h0 h1]
  · change (p.1 + p.2 * b) / b = p.2
    rw [Int.add_mul_ediv_right _ _ hb.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

def mixedMoment (f : I → ℤ × ℤ) (u v : ℕ) : ℤ :=
  ∑ i, (f i).1 ^ u * (f i).2 ^ v

theorem encoded_moment_eq_mixed (b : ℤ) (f : I → ℤ × ℤ) (k : ℕ) :
    moment (histogram (encodePair b ∘ f)) k =
      ∑ t ∈ Finset.range (k + 1), ((k.choose t : ℤ) * b ^ t) * mixedMoment f (k - t) t := by
  rw [histogram_moment]
  have hp (p : ℤ × ℤ) : encodePair b p ^ k =
      ∑ t ∈ Finset.range (k + 1), ((k.choose t : ℤ) * b ^ t) * (p.1 ^ (k - t) * p.2 ^ t) := by
    rw [encodePair, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_pow]
    ring
  simp_rw [Function.comp_apply, hp, mixedMoment, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pair_histogram_eq_of_mixed (b : ℤ) (hb : 0 < b) (f g : I → ℤ × ℤ)
    (hf : ∀ i, 0 ≤ (f i).1 ∧ (f i).1 < b) (hg : ∀ i, 0 ≤ (g i).1 ∧ (g i).1 < b)
    (r : ℕ) (hr : 0 < r)
    (hsf : (histogram (encodePair b ∘ f)).toFinset.card ≤ r)
    (hsg : (histogram (encodePair b ∘ g)).toFinset.card ≤ r)
    (h : ∀ u v, 0 < u + v → u + v ≤ min (Fintype.card I) (2 * r - 1) →
      mixedMoment f u v = mixedMoment g u v) :
    (Finset.univ : Finset I).val.map f = (Finset.univ : Finset I).val.map g := by
  have he := histogram_eq_of_symmetry_reduced_moments _ _ r hr hsf hsg (fun k hk0 hk => by
    rw [encoded_moment_eq_mixed, encoded_moment_eq_mixed]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [h (k - t) t (by omega) (by omega)])
  have hd (a : I → ℤ × ℤ) (ha : ∀ i, 0 ≤ (a i).1 ∧ (a i).1 < b) :
      (histogram (encodePair b ∘ a)).map (decodePair b) = (Finset.univ : Finset I).val.map a := by
    rw [histogram, Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => decodePair_encodePair b hb _ (ha i).1 (ha i).2)
  rw [← hd f hf, ← hd g hg, he]

end QMSG.OrbitMoments

namespace QMSG.MarkedWalk

open scoped BigOperators Matrix
open OrbitMoments

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

/-- The exclusive cutoff N permits the pair at distance L to be
(C_(L), C_(L-1)) even when L = 0. -/
noncomputable def cumulativeCount (label : A → G) (N : ℕ) (x y : G) : ℤ :=
  ∑ t ∈ Finset.range N, count label t x y

omit [Fintype G] in
private theorem count_ge_zero (label : A → G) (L : ℕ) (x y : G) : 0 ≤ count label L x y := by
  unfold count
  positivity

omit [Fintype G] in
theorem cumulativeCount_pos_iff (M : GeneratingAlphabet A G) (N : ℕ) (g : G) :
    0 < cumulativeCount M.letter N 1 g ↔ M.wordLength g < N := by
  rw [cumulativeCount, Finset.sum_pos_iff_of_nonneg (fun _ _ => count_ge_zero _ _ _ _)]
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨w, hw, hv⟩ := (count_pos_iff _ _ _ _).1 hp
    rw [one_mul] at hv
    exact ((M.wordLength_le hv).trans_eq hw).trans_lt (Finset.mem_range.mp ht)
  · intro h
    obtain ⟨w, hv, hw⟩ := M.wordLength_attained g
    exact ⟨_, Finset.mem_range.mpr h, (count_pos_iff _ _ _ _).2 ⟨w, hw, by rw [one_mul]; exact hv⟩⟩

omit [Fintype G] in
theorem cumulativeCount_zero_iff (M : GeneratingAlphabet A G) (N : ℕ) (g : G) :
    cumulativeCount M.letter N 1 g = 0 ↔ N ≤ M.wordLength g := by
  have hn : 0 ≤ cumulativeCount M.letter N 1 g :=
    Finset.sum_nonneg (fun _ _ => count_ge_zero _ _ _ _)
  rw [← not_lt, ← cumulativeCount_pos_iff]
  omega

omit [Fintype G] in
theorem cumulativePair_eq_iff_geodesic (M : GeneratingAlphabet A G) (L : ℕ) (g : G)
    (m : ℤ) (hm : 0 < m) :
    (cumulativeCount M.letter (L + 1) 1 g, cumulativeCount M.letter L 1 g) = (m, 0) ↔
      M.wordLength g = L ∧ geodesicCount M g = m := by
  constructor
  · intro hp
    have h0 : cumulativeCount M.letter L 1 g = 0 := congrArg Prod.snd hp
    have h1 : cumulativeCount M.letter (L + 1) 1 g = m := congrArg Prod.fst hp
    have hlo := (cumulativeCount_zero_iff M L g).1 h0
    have hhi := (cumulativeCount_pos_iff M (L+1) g).1 (by rwa [h1])
    have hl : M.wordLength g = L := by omega
    refine ⟨hl, ?_⟩
    rw [cumulativeCount, Finset.sum_range_succ, ← cumulativeCount, h0, zero_add] at h1
    simpa [geodesicCount, hl] using h1
  · rintro ⟨hl, hg⟩
    have h0 := (cumulativeCount_zero_iff M L g).2 hl.ge
    apply Prod.ext
    · change cumulativeCount M.letter (L+1) 1 g = m
      rw [cumulativeCount, Finset.sum_range_succ, ← cumulativeCount, h0, zero_add]
      simpa [geodesicCount, hl] using hg
    · exact h0

attribute [local instance] Classical.decEq

noncomputable def cumulativeWalk (label : A → G) (N : ℕ) : Matrix G G ℤ :=
  ∑ t ∈ Finset.range N, adjacency label ^ t

theorem cumulativeWalk_apply (label : A → G) (N : ℕ) (x y : G) :
    cumulativeWalk label N x y = cumulativeCount label N x y := by
  simp [cumulativeWalk, cumulativeCount, Matrix.sum_apply, pow_adjacency_apply]

noncomputable def mixedCumulativeTrace (label : A → G) (L u v : ℕ) (h : G) : ℤ :=
  productTwistedTrace (Sum.elim (fun _ : Fin u => cumulativeWalk label (L+1))
    (fun _ : Fin v => cumulativeWalk label L)) h

theorem mixedCumulativeTrace_eq_orbitMixed (label : A → G) (L u v : ℕ) (h : G) :
    mixedCumulativeTrace label L u v h = (centralizerSize h : ℤ) *
      ∑ z ∈ conjugateFinset h, cumulativeCount label (L+1) 1 z ^ u *
        cumulativeCount label L 1 z ^ v := by
  rw [mixedCumulativeTrace, productTwistedTrace_eq_orbitProduct]
  · simp [Fintype.prod_sum_type, cumulativeWalk_apply]
  · intro i x y
    have hc (N : ℕ) : cumulativeWalk label N x y = cumulativeWalk label N 1 (x⁻¹ * y) := by
      simp only [cumulativeWalk_apply, cumulativeCount]
      apply Finset.sum_congr rfl
      intro t _
      simpa using (count_left label t x⁻¹ x y).symm
    cases i <;> exact hc _

noncomputable def cumulativeProfile (label : A → G) (h : G) (L : ℕ)
    (g : ↥(conjugateFinset h)) : ℤ × ℤ :=
  (cumulativeCount label (L + 1) 1 g.val, cumulativeCount label L 1 g.val)

def countBase (A : Type*) [Fintype A] (L : ℕ) : ℤ :=
  1 + ∑ t ∈ Finset.range (L + 1), (Fintype.card A : ℤ) ^ t

omit [Fintype G] in
theorem count_le_wordCapacity (label : A → G) (t : ℕ) (x y : G) :
    count label t x y ≤ (Fintype.card A : ℤ) ^ t := by
  classical
  induction t generalizing x with
  | zero =>
    rw [count_zero]
    split <;> simp
  | succ t ih =>
    rw [count_succ, pow_succ]
    calc
      _ ≤ ∑ _ : A, (Fintype.card A : ℤ) ^ t := Finset.sum_le_sum fun _ _ => ih _
      _ = _ := by simp [mul_comm]

theorem cumulativeProfile_digit (label : A → G) (h : G) (L : ℕ)
    (g : ↥(conjugateFinset h)) :
    0 ≤ (cumulativeProfile label h L g).1 ∧
      (cumulativeProfile label h L g).1 < countBase A L := by
  change 0 ≤ cumulativeCount label (L+1) 1 g.val ∧
    cumulativeCount label (L+1) 1 g.val < countBase A L
  refine ⟨Finset.sum_nonneg (fun _ _ => count_ge_zero _ _ _ _), ?_⟩
  have hle : cumulativeCount label (L+1) 1 g.val ≤
      ∑ t ∈ Finset.range (L+1), (Fintype.card A : ℤ)^t :=
    Finset.sum_le_sum fun t _ => count_le_wordCapacity label t _ _
  unfold countBase
  omega

theorem cumulative_histogram_eq_of_mixed_traces (f g : A → G) (h : G) (L r : ℕ)
    (hr : 0 < r)
    (hf : (histogram (encodePair (countBase A L) ∘ cumulativeProfile f h L)).toFinset.card ≤ r)
    (hg : (histogram (encodePair (countBase A L) ∘ cumulativeProfile g h L)).toFinset.card ≤ r)
    (htrace : ∀ u v, 0 < u + v → u + v ≤ min (conjugateFinset h).card (2 * r - 1) →
      mixedCumulativeTrace f L u v h = mixedCumulativeTrace g L u v h) :
    (Finset.univ : Finset ↥(conjugateFinset h)).val.map (cumulativeProfile f h L) =
      (Finset.univ : Finset ↥(conjugateFinset h)).val.map (cumulativeProfile g h L) := by
  have hb : 0 < countBase A L := by unfold countBase; positivity
  apply pair_histogram_eq_of_mixed _ hb _ _ (cumulativeProfile_digit f h L)
    (cumulativeProfile_digit g h L) r hr hf hg
  intro u v huv0 huv
  have he := htrace u v huv0 (by simpa using huv)
  rw [mixedCumulativeTrace_eq_orbitMixed, mixedCumulativeTrace_eq_orbitMixed] at he
  have hk : (centralizerSize h : ℤ) ≠ 0 := by exact_mod_cast (centralizerSize_pos h).ne'
  have hs (a : A → G) : mixedMoment (cumulativeProfile a h L) u v =
      ∑ z ∈ conjugateFinset h, cumulativeCount a (L + 1) 1 z ^ u *
        cumulativeCount a L 1 z ^ v :=
    Finset.sum_coe_sort (conjugateFinset h) (fun z =>
      cumulativeCount a (L + 1) 1 z ^ u * cumulativeCount a L 1 z ^ v)
  rw [hs, hs]
  exact mul_left_cancel₀ hk he

noncomputable def orbitJointCount (M : GeneratingAlphabet A G) (h : G) (L : ℕ) (m : ℤ) : ℕ :=
  ((Finset.univ : Finset ↥(conjugateFinset h)).filter fun g =>
    M.wordLength g.val = L ∧ geodesicCount M g.val = m).card

theorem cumulative_histogram_count_eq_orbitJointCount (M : GeneratingAlphabet A G)
    (h : G) (L : ℕ) (m : ℤ) (hm : 0 < m) :
    ((Finset.univ : Finset ↥(conjugateFinset h)).val.map
      (cumulativeProfile M.letter h L)).count (m, 0) = orbitJointCount M h L m := by
  rw [Multiset.count_map, ← Finset.filter_val]
  unfold orbitJointCount
  apply congrArg Finset.card
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eq_comm]
  exact cumulativePair_eq_iff_geodesic M L g.val m hm

theorem orbitJointCount_eq_of_mixed_traces (M N : GeneratingAlphabet A G) (h : G) (L r : ℕ)
    (hr : 0 < r)
    (hf : (histogram (encodePair (countBase A L) ∘ cumulativeProfile M.letter h L)).toFinset.card ≤ r)
    (hg : (histogram (encodePair (countBase A L) ∘ cumulativeProfile N.letter h L)).toFinset.card ≤ r)
    (htrace : ∀ u v, 0 < u + v → u + v ≤ min (conjugateFinset h).card (2 * r - 1) →
      mixedCumulativeTrace M.letter L u v h = mixedCumulativeTrace N.letter L u v h)
    (m : ℤ) (hm : 0 < m) : orbitJointCount M h L m = orbitJointCount N h L m := by
  rw [← cumulative_histogram_count_eq_orbitJointCount M h L m hm,
    ← cumulative_histogram_count_eq_orbitJointCount N h L m hm,
    cumulative_histogram_eq_of_mixed_traces _ _ h L r hr hf hg htrace]

theorem exact_histogram_eq_of_power_traces (f g : A → G) (h : G) (L r : ℕ)
    (hr : 0 < r)
    (hf : (histogram (fun z : ↥(conjugateFinset h) => count f L 1 z.val)).toFinset.card ≤ r)
    (hg : (histogram (fun z : ↥(conjugateFinset h) => count g L 1 z.val)).toFinset.card ≤ r)
    (htrace : ∀ k, 0 < k → k ≤ min (conjugateFinset h).card (2 * r - 1) →
      powerTwistedTrace f L k h = powerTwistedTrace g L k h) :
    histogram (fun z : ↥(conjugateFinset h) => count f L 1 z.val) =
      histogram (fun z : ↥(conjugateFinset h) => count g L 1 z.val) := by
  apply histogram_eq_of_symmetry_reduced_moments _ _ r hr hf hg
  intro k hk hle
  have he := htrace k hk (by simpa using hle)
  rw [powerTwistedTrace_eq_orbitMoment, powerTwistedTrace_eq_orbitMoment] at he
  have hne : (centralizerSize h : ℤ) ≠ 0 := by exact_mod_cast (centralizerSize_pos h).ne'
  rw [histogram_moment, histogram_moment]
  calc
    _ = ∑ z ∈ conjugateFinset h, count f L 1 z ^ k :=
      Finset.sum_coe_sort (conjugateFinset h) (fun z => count f L 1 z ^ k)
    _ = ∑ z ∈ conjugateFinset h, count g L 1 z ^ k := mul_left_cancel₀ hne he
    _ = _ := (Finset.sum_coe_sort (conjugateFinset h) (fun z => count g L 1 z ^ k)).symm

noncomputable def unreachedAt (label : A → G) (h : G) (N : ℕ) : Finset G :=
  (conjugateFinset h).filter fun g => cumulativeCount label N 1 g = 0

theorem orbitDistanceCount_eq_zero_difference (M : GeneratingAlphabet A G) (h : G) (L : ℕ) :
    ((conjugateFinset h).filter fun g => M.wordLength g = L).card =
      (unreachedAt M.letter h L).card - (unreachedAt M.letter h (L+1)).card := by
  have hsub : unreachedAt M.letter h (L+1) ⊆ unreachedAt M.letter h L := by
    intro x hx
    obtain ⟨ho, hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨ho, (cumulativeCount_zero_iff M L x).2
      ((Nat.le_succ L).trans ((cumulativeCount_zero_iff M (L+1) x).1 hz))⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  apply congrArg Finset.card
  ext g
  constructor
  · intro hg
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ho,
      (cumulativeCount_zero_iff M L g).2 he.ge⟩, ?_⟩
    intro hn
    have hk := (cumulativeCount_zero_iff M (L+1) g).1 (Finset.mem_filter.mp hn).2
    omega
  · intro hg
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨ho, hz⟩ := Finset.mem_filter.mp hm
    have hlo := (cumulativeCount_zero_iff M L g).1 hz
    have hhi : ¬ L + 1 ≤ M.wordLength g := fun hle =>
      hn (Finset.mem_filter.mpr ⟨ho, (cumulativeCount_zero_iff M (L+1) g).2 hle⟩)
    exact Finset.mem_filter.mpr ⟨ho, by omega⟩

end QMSG.MarkedWalk
