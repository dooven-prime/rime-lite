import QMSG.FixedWeightMomentReconstruction
import QMSG.JointGeodesicHistogram
import QMSG.SL2MomentSymmetries

namespace QMSG.OrbitMoments

open scoped BigOperators

def packPrefix {n : ℕ} (b : ℤ) (f : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, f i * b ^ i.val

def unpackPrefix (b : ℤ) : (n : ℕ) → ℤ → Fin n → ℤ
  | 0, _, i => Fin.elim0 i
  | n+1, z, i => Fin.cases (z % b) (unpackPrefix b n (z / b)) i

theorem packPrefix_succ (b : ℤ) {n : ℕ} (f : Fin (n+1) → ℤ) :
    packPrefix b f = encodePair b (f 0, packPrefix b (fun i => f i.succ)) := by
  rw [packPrefix, Fin.sum_univ_succ, encodePair, packPrefix]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, Finset.sum_mul]

theorem unpackPrefix_packPrefix (b : ℤ) (hb : 0 < b) {n : ℕ} (f : Fin n → ℤ)
    (hf : ∀ i, 0 ≤ f i ∧ f i < b) : unpackPrefix b n (packPrefix b f) = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [packPrefix_succ]
    have hd := decodePair_encodePair b hb (f 0, packPrefix b (fun i => f i.succ)) (hf 0).1 (hf 0).2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Prod.fst hd
    · have hz : encodePair b (f 0, packPrefix b (fun i => f i.succ)) / b =
          packPrefix b (fun i => f i.succ) := congrArg Prod.snd hd
      change unpackPrefix b n (encodePair b (f 0, packPrefix b (fun i => f i.succ)) / b) j = _
      rw [hz, ih _ (fun i => hf i.succ)]

variable {I : Type*} [Fintype I] {n k : ℕ}

/-- Repeated locations encode the exponents of an ordinary mixed
monomial, without choosing a multinomial expansion convention. -/
def prefixMixedMoment (f : I → Fin n → ℤ) (loc : Fin k → Fin n) : ℤ :=
  ∑ i, ∏ j, f i (loc j)

theorem packedPrefix_moment_eq_mixed (b : ℤ) (f : I → Fin n → ℤ) (k : ℕ) :
    moment (histogram (packPrefix b ∘ f)) k =
      ∑ loc : Fin k → Fin n, prefixMixedMoment f loc * ∏ j, b ^ (loc j).val := by
  rw [histogram_moment]
  simp_rw [Function.comp_apply, packPrefix, Fintype.sum_pow, Finset.prod_mul_distrib,
    prefixMixedMoment, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem packedPrefix_moment_eq_of_mixed (b : ℤ) (f g : I → Fin n → ℤ) (k : ℕ)
    (h : ∀ loc : Fin k → Fin n, prefixMixedMoment f loc = prefixMixedMoment g loc) :
    moment (histogram (packPrefix b ∘ f)) k = moment (histogram (packPrefix b ∘ g)) k := by
  rw [packedPrefix_moment_eq_mixed, packedPrefix_moment_eq_mixed]
  simp only [h]

theorem prefix_histogram_eq_of_packed (b : ℤ) (hb : 0 < b) (f g : I → Fin n → ℤ)
    (hf : ∀ i j, 0 ≤ f i j ∧ f i j < b) (hg : ∀ i j, 0 ≤ g i j ∧ g i j < b)
    (he : histogram (packPrefix b ∘ f) = histogram (packPrefix b ∘ g)) :
    (Finset.univ : Finset I).val.map f = (Finset.univ : Finset I).val.map g := by
  have hu (a : I → Fin n → ℤ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j < b) :
      (histogram (packPrefix b ∘ a)).map (unpackPrefix b n) =
        (Finset.univ : Finset I).val.map a := by
    rw [histogram, Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => unpackPrefix_packPrefix b hb (a i) (ha i))
  rw [← hu f hf, ← hu g hg, he]

end QMSG.OrbitMoments

namespace QMSG.MarkedWalk

open scoped BigOperators Matrix
open OrbitMoments

attribute [local instance] Classical.decEq

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

noncomputable def mixedLengthTrace (label : A → G) {k : ℕ} (lengths : Fin k → ℕ)
    (h : G) : ℤ := productTwistedTrace (fun i => adjacency label ^ lengths i) h

theorem mixedLengthTrace_eq_orbitMixed (label : A → G) {k : ℕ} (lengths : Fin k → ℕ) (h : G) :
    mixedLengthTrace label lengths h =
      (centralizerSize h : ℤ) * ∑ z ∈ conjugateFinset h, ∏ i, count label (lengths i) 1 z := by
  rw [mixedLengthTrace, productTwistedTrace_eq_orbitProduct]
  · simp [pow_adjacency_apply]
  · intro i x y
    simp only [pow_adjacency_apply]
    simpa using (count_left label (lengths i) x⁻¹ x y).symm

noncomputable def countPrefix (label : A → G) (h : G) (B : ℕ)
    (g : ↥(conjugateFinset h)) (i : Fin (B+1)) : ℤ := count label i.val 1 g.val

def prefixBase (A : Type*) [Fintype A] (B : ℕ) : ℤ := 1 + (Fintype.card A : ℤ)^B

theorem countPrefix_digits [Nonempty A] (label : A → G) (h : G) (B : ℕ)
    (g : ↥(conjugateFinset h)) (i : Fin (B+1)) :
    0 ≤ countPrefix label h B g i ∧ countPrefix label h B g i < prefixBase A B := by
  change 0 ≤ count label i.val 1 g.val ∧ count label i.val 1 g.val < prefixBase A B
  refine ⟨by unfold count; positivity, ?_⟩
  have hd : (1:ℤ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have he := (count_le_wordCapacity label i.val 1 g.val).trans
    (pow_le_pow_right₀ hd (Nat.lt_succ_iff.mp i.isLt))
  unfold prefixBase
  omega

theorem encodedCountPrefix_moments_eq_of_mixed_traces (f g : A → G) (h : G) (B k : ℕ)
    (he : ∀ loc : Fin k → Fin (B+1),
      mixedLengthTrace f (fun i => (loc i).val) h = mixedLengthTrace g (fun i => (loc i).val) h) :
    moment (histogram (packPrefix (prefixBase A B) ∘ countPrefix f h B)) k =
      moment (histogram (packPrefix (prefixBase A B) ∘ countPrefix g h B)) k := by
  apply packedPrefix_moment_eq_of_mixed
  intro loc
  have he' := he loc
  rw [mixedLengthTrace_eq_orbitMixed, mixedLengthTrace_eq_orbitMixed] at he'
  have hk : (centralizerSize h : ℤ) ≠ 0 := by exact_mod_cast (centralizerSize_pos h).ne'
  have hs (label : A → G) : prefixMixedMoment (countPrefix label h B) loc =
      ∑ z ∈ conjugateFinset h, ∏ i, count label (loc i).val 1 z :=
    Finset.sum_coe_sort (conjugateFinset h) (fun z => ∏ i, count label (loc i).val 1 z)
  rw [hs, hs]
  exact mul_left_cancel₀ hk he'

/-- Recover all exact-length counts up to B jointly, but with the
endpoint labels forgotten. Only total degree is bounded uniformly. -/
theorem countPrefix_histogram_eq_of_mixed_traces [Nonempty A] (f g : A → G)
    (h : G) (B r : ℕ) (hr : 0 < r)
    (hf : (histogram (packPrefix (prefixBase A B) ∘ countPrefix f h B)).toFinset.card ≤ r)
    (hg : (histogram (packPrefix (prefixBase A B) ∘ countPrefix g h B)).toFinset.card ≤ r)
    (he : ∀ k, 0 < k → k ≤ min (conjugateFinset h).card (2*r-1) →
      ∀ loc : Fin k → Fin (B+1),
        mixedLengthTrace f (fun i => (loc i).val) h = mixedLengthTrace g (fun i => (loc i).val) h) :
    (Finset.univ : Finset ↥(conjugateFinset h)).val.map (countPrefix f h B) =
      (Finset.univ : Finset ↥(conjugateFinset h)).val.map (countPrefix g h B) := by
  have hb : 0 < prefixBase A B := by unfold prefixBase; positivity
  apply prefix_histogram_eq_of_packed _ hb _ _ (countPrefix_digits f h B) (countPrefix_digits g h B)
  apply histogram_eq_of_symmetry_reduced_moments _ _ r hr hf hg
  intro k hk hbound
  exact encodedCountPrefix_moments_eq_of_mixed_traces f g h B k
    (he k hk (by simpa using hbound))

theorem countPrefix_histogram_eq_of_four_weights228 [Nonempty A] (f g : A → G)
    (h : G) (B : ℕ)
    (hf : HasWeights228 (histogram (packPrefix (prefixBase A B) ∘ countPrefix f h B)))
    (hg : HasWeights228 (histogram (packPrefix (prefixBase A B) ∘ countPrefix g h B)))
    (he : ∀ k, 0 < k → k ≤ 4 → ∀ loc : Fin k → Fin (B+1),
      mixedLengthTrace f (fun i => (loc i).val) h = mixedLengthTrace g (fun i => (loc i).val) h) :
    (Finset.univ : Finset ↥(conjugateFinset h)).val.map (countPrefix f h B) =
      (Finset.univ : Finset ↥(conjugateFinset h)).val.map (countPrefix g h B) := by
  have hb : 0 < prefixBase A B := by unfold prefixBase; positivity
  apply prefix_histogram_eq_of_packed _ hb _ _ (countPrefix_digits f h B) (countPrefix_digits g h B)
  exact histogram_eq_of_four_moments_weights228 hf hg
    (fun k hk hbound => encodedCountPrefix_moments_eq_of_mixed_traces f g h B k (he k hk hbound))

theorem cumulative_histogram_eq_of_four_weights228 (f g : A → G) (h : G) (L : ℕ)
    (hf : HasWeights228 (histogram (encodePair (countBase A L) ∘ cumulativeProfile f h L)))
    (hg : HasWeights228 (histogram (encodePair (countBase A L) ∘ cumulativeProfile g h L)))
    (he : ∀ u v, 0 < u+v → u+v ≤ 4 →
      mixedCumulativeTrace f L u v h = mixedCumulativeTrace g L u v h) :
    (Finset.univ : Finset ↥(conjugateFinset h)).val.map (cumulativeProfile f h L) =
      (Finset.univ : Finset ↥(conjugateFinset h)).val.map (cumulativeProfile g h L) := by
  let b := countBase A L
  have hpack := histogram_eq_of_four_moments_weights228 hf hg (fun k hk hk' => by
    rw [encoded_moment_eq_mixed, encoded_moment_eq_mixed]
    apply Finset.sum_congr rfl
    intro t ht
    have htle := Finset.mem_range.mp ht
    have he' := he (k-t) t (by omega) (by omega)
    rw [mixedCumulativeTrace_eq_orbitMixed, mixedCumulativeTrace_eq_orbitMixed] at he'
    have hs (a : A → G) : mixedMoment (cumulativeProfile a h L) (k-t) t =
        ∑ z ∈ conjugateFinset h, cumulativeCount a (L+1) 1 z ^ (k-t) *
          cumulativeCount a L 1 z ^ t :=
      Finset.sum_coe_sort (conjugateFinset h) (fun z =>
        cumulativeCount a (L+1) 1 z ^ (k-t) * cumulativeCount a L 1 z ^ t)
    rw [hs, hs, mul_left_cancel₀ (by exact_mod_cast (centralizerSize_pos h).ne') he'])
  have hb : 0 < b := by unfold b countBase; positivity
  have hd (a : A → G) :
      (histogram (encodePair b ∘ cumulativeProfile a h L)).map (decodePair b) =
        (Finset.univ : Finset ↥(conjugateFinset h)).val.map (cumulativeProfile a h L) := by
    rw [histogram, Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => decodePair_encodePair b hb _
      (cumulativeProfile_digit a h L i).1 (cumulativeProfile_digit a h L i).2)
  rw [← hd f, ← hd g, hpack]

end QMSG.MarkedWalk

namespace QMSG.SL2Tower

open scoped MatrixGroups
open QMSG.MarkedWalk QMSG.OrbitMoments

theorem modThree_prefix_eq_of_five_mixed_traces (d : ℕ) [NeZero d]
    [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (h : SL(2, ZMod (d*3)))
    (hh : adjacentReduction d 3 h = 1) (B : ℕ) (f : Fin 4 → SL(2, ZMod (d*3)))
    (hf : (histogram (packPrefix (prefixBase (Fin 4) B) ∘ countPrefix f h B)).toFinset.card ≤ 3)
    (he : ∀ k, 0 < k → k ≤ 5 → ∀ loc : Fin k → Fin (B+1),
      mixedLengthTrace (elementaryLabels (d*3)) (fun i => (loc i).val) h =
        mixedLengthTrace f (fun i => (loc i).val) h) :
    (Finset.univ : Finset ↥(conjugateFinset h)).val.map
        (countPrefix (elementaryLabels (d*3)) h B) =
      (Finset.univ : Finset ↥(conjugateFinset h)).val.map (countPrefix f h B) := by
  refine countPrefix_histogram_eq_of_mixed_traces _ _ h B 3 (by decide) ?_ hf ?_
  · exact modThree_orbit_profile_support_le_three d hd h hh
      (fun c => packPrefix (prefixBase (Fin 4) B) (fun i : Fin (B+1) => c i.val))
  · intro k hpos hle
    exact he k hpos (hle.trans (min_le_right _ _))

end QMSG.SL2Tower
