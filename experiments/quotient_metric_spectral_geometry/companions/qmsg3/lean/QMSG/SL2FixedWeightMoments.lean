import QMSG.CountPrefixReconstruction

namespace QMSG.ModThreeSymmetries

open QMSG.OrbitMoments

def splitPoints : Finset Tangent := Finset.univ.filter fun t => discriminant t = 1

private def heavy : Tangent := (1,0,1)
private def light₁ : Tangent := (0,1,1)
private def light₂ : Tangent := (1,0,0)

private theorem split_val :
    splitPoints.val = (images heavy).val + (images light₁).val + (images light₂).val := by
  decide

private theorem eq_of_mem_images (f : Tangent → ℤ) {x y : Tangent} (hy : y ∈ images x)
    (hn : ∀ t, f (neg t) = f t) (hj : ∀ t, f (turn t) = f t)
    (hd : ∀ t, f (sign t) = f t) : f y = f x := by
  simp [images] at hy
  rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [hn, hj, hd]

private theorem map_images (f : Tangent → ℤ) (x : Tangent)
    (hn : ∀ t, f (neg t) = f t) (hj : ∀ t, f (turn t) = f t)
    (hd : ∀ t, f (sign t) = f t) :
    (images x).val.map f = Multiset.replicate (images x).card (f x) := by
  rw [Finset.card_def, ← Multiset.card_map f (images x).val]
  apply Multiset.eq_replicate_card.mpr
  intro y hy
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
  exact eq_of_mem_images f ht hn hj hd

theorem split_histogram_has_weights228 (f : Tangent → ℤ)
    (hn : ∀ t, f (neg t) = f t) (hj : ∀ t, f (turn t) = f t)
    (hd : ∀ t, f (sign t) = f t) : HasWeights228 (splitPoints.val.map f) := by
  have hs₈ : (images heavy).card = 8 := by decide
  have hs₁ : (images light₁).card = 2 := by decide
  have hs₂ : (images light₂).card = 2 := by decide
  refine ⟨f heavy, f light₁, f light₂, ?_⟩
  rw [split_val, Multiset.map_add, Multiset.map_add, map_images f heavy hn hj hd,
    map_images f light₁ hn hj hd, map_images f light₂ hn hj hd, hs₈, hs₁, hs₂]
  rfl

private def smallReps (t : Tangent) : Finset Tangent :=
  if t = (0,0,0) then {(0,0,0)}
  else if discriminant t = 0 then {(0,0,1), (1,1,2)}
  else {(0,1,2), (1,1,1)}

private theorem smallReps_card (t : Tangent) : (smallReps t).card ≤ 2 :=
  (by decide : ∀ t : Tangent, (smallReps t).card ≤ 2) t

private theorem smallReps_cover {t y : Tangent} (ht : discriminant t ≠ 1)
    (hy : discriminant y = discriminant t) (hz : t = (0,0,0) ↔ y = (0,0,0)) :
    ∃ a ∈ smallReps t, a ∈ images y :=
  (by decide : ∀ t y : Tangent, discriminant t ≠ 1 → discriminant y = discriminant t →
    (t = (0,0,0) ↔ y = (0,0,0)) → ∃ a ∈ smallReps t, a ∈ images y) t y ht hy hz

end QMSG.ModThreeSymmetries

namespace QMSG.SL2Tower

open scoped Matrix MatrixGroups
open QMSG.ModThreeSymmetries QMSG.MarkedWalk QMSG.OrbitMoments

private theorem baseReduction_three_surjective (d : ℕ) :
    Function.Surjective (baseReduction d 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro g
  induction g using Matrix.SL2.transvection_induction with
  | htransvec i j hij c =>
    obtain ⟨b, hb⟩ := reduceBase_surjective d 3 c
    refine ⟨Matrix.SpecialLinearGroup.transvection hij b, Subtype.ext ?_⟩
    change (reduceBase d 3).mapMatrix (Matrix.SpecialLinearGroup.transvection hij b).val =
      (Matrix.SpecialLinearGroup.transvection hij c).val
    simp only [Matrix.SpecialLinearGroup.transvection_coe, map_add, map_one]
    congr 1
    ext i' j'
    by_cases hi : i = i' <;> by_cases hj : j = j' <;>
      simp [hi, hj, hb]
  | hmul g h hg hh =>
    obtain ⟨u, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := hh
    exact ⟨u*v, map_mul _ _ _⟩

private def fromEntries (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : Mat 3 :=
  !![x.1,x.2.1; x.2.2.1,x.2.2.2]

private theorem split_from_diagonal (t : Tangent) (ht : discriminant t = 1) :
    ∃ g : SL(2, ZMod 3), adjoint 3 g (tangentMatrix (1,0,0)) = tangentMatrix t := by
  have h : ∀ t : Tangent, discriminant t = 1 →
      ∃ x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, (fromEntries x).det = 1 ∧
        fromEntries x * (tangentMatrix (1,0,0)).val = (tangentMatrix t).val * fromEntries x := by
    decide
  obtain ⟨x, hdet, hx⟩ := h t ht
  let g : SL(2, ZMod 3) := ⟨fromEntries x, hdet⟩
  refine ⟨g, Subtype.ext ?_⟩
  have he : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  change fromEntries x * (tangentMatrix (1,0,0)).val * g⁻¹.val = _
  rw [hx, mul_assoc]
  change (tangentMatrix t).val * (g.val * g⁻¹.val) = _
  rw [he, mul_one]

private theorem tangentChart_injective (d : ℕ) [NeZero d] (hd : 3 ∣ d) :
    Function.Injective (tangentChart d hd) := by
  intro s t h
  have he := adjacentChart_injective d 3 hd h
  simpa [tangentCoords, tangentMatrix] using congrArg tangentCoords he

private theorem tangentChart_zero (d : ℕ) [NeZero d] (hd : 3 ∣ d) :
    tangentChart d hd (0,0,0) = 1 := by
  apply Subtype.ext
  have h : (tangentMatrix (0,0,0)).val = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tangentMatrix]
  change 1 + scaleMatrix d 3 (tangentMatrix (0,0,0)).val = 1
  rw [h, scaleMatrix_zero, add_zero]

private theorem conjugate_coordinates (d : ℕ) [NeZero d] (hd : 3 ∣ d)
    (t : Tangent) (x : SL(2, ZMod (d*3))) :
    ∃ y : Tangent, tangentChart d hd y = x⁻¹ * tangentChart d hd t * x ∧
      discriminant y = discriminant t ∧ (t = (0,0,0) ↔ y = (0,0,0)) := by
  let s := baseReduction d 3 x⁻¹
  let B := adjoint 3 s (tangentMatrix t)
  let y := tangentCoords B
  have hy : tangentMatrix y = B := tangentMatrix_coords B
  have he : tangentChart d hd y = x⁻¹ * tangentChart d hd t * x := by
    rw [tangentChart, hy, ← adjacentChart_conjugate d 3 hd x⁻¹, inv_inv]
    rfl
  refine ⟨y, he, ?_, ?_⟩
  · rw [tangent_det, hy, tangent_det]
    change -(s.val * (tangentMatrix t).val * s⁻¹.val).det = _
    simp only [Matrix.det_mul, s.property, (s⁻¹).property, one_mul, mul_one]
  · constructor
    · intro ht
      apply tangentChart_injective d hd
      rw [he, ht, tangentChart_zero]
      simp
    · intro ht
      apply tangentChart_injective d hd
      rw [ht, tangentChart_zero] at he
      have hx := congrArg (fun a => x*a*x⁻¹) he
      simpa [tangentChart_zero, mul_assoc] using hx.symm

private theorem mem_conjugate_iff {G : Type*} [Group G] [Fintype G] {h g : G} :
    g ∈ conjugateFinset h ↔ ∃ x : G, x⁻¹ * h * x = g := by
  classical
  simp [conjugateFinset]

private theorem histogram_subtype {G : Type*} [Fintype G] (s : Finset G) (f : G → ℤ) :
    histogram (fun g : ↥s => f g.val) = s.val.map f := by
  classical
  change (Finset.univ : Finset ↥s).val.map (Subtype.restrict (· ∈ s) f) = _
  rw [Finset.univ_val_map_subtype_restrict]
  simp

attribute [local instance] Classical.decEq

private theorem split_image_chart (d : ℕ) [NeZero d] [Fintype (SL(2, ZMod (d*3)))]
    (hd : 3 ∣ d) (t : Tangent) (ht : discriminant t = 1) :
    splitPoints.image (tangentChart d hd) = conjugateFinset (tangentChart d hd t) := by
  let bottom := tangentChart d hd (1,0,0)
  have hconj (y : Tangent) (hy : discriminant y = 1) :
      ∃ g : SL(2, ZMod (d*3)), g * bottom * g⁻¹ = tangentChart d hd y := by
    obtain ⟨v, hv⟩ := split_from_diagonal y hy
    obtain ⟨g, hg⟩ := baseReduction_three_surjective d v
    refine ⟨g, ?_⟩
    change g * adjacentChart d 3 hd (tangentMatrix (1,0,0)) * g⁻¹ = _
    rw [adjacentChart_conjugate, hg, hv]
    rfl
  ext g
  rw [mem_conjugate_iff]
  constructor
  · intro hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨u, hu⟩ := hconj t ht
    obtain ⟨v, hv⟩ := hconj y (Finset.mem_filter.mp hy).2
    refine ⟨u*v⁻¹, ?_⟩
    rw [← hu, ← hv]
    simp [mul_assoc]
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hD, _⟩ := conjugate_coordinates d hd t x
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.trans ht⟩, hy.trans hx⟩

/-- The actual split orbit, not merely the ambient set of possible
values, has the fixed weights 8, 2, 2 at every adjacent depth. -/
theorem modThree_split_has_weights228 (d : ℕ) [NeZero d] [Fintype (SL(2, ZMod (d*3)))]
    (hd : 3 ∣ d) (t : Tangent) (ht : discriminant t = 1) (F : (ℕ → ℤ) → ℤ) :
    HasWeights228 (histogram (fun g : ↥(conjugateFinset (tangentChart d hd t)) =>
      F (fun L => count (elementaryLabels (d*3)) L 1 g.val))) := by
  let f (g : SL(2, ZMod (d*3))) := F (fun L => count (elementaryLabels (d*3)) L 1 g)
  change HasWeights228 (histogram (fun g : ↥(conjugateFinset (tangentChart d hd t)) => f g.val))
  rw [histogram_subtype, ← split_image_chart d hd t ht,
    Finset.image_val_of_injOn (tangentChart_injective d hd).injOn, Multiset.map_map]
  exact split_histogram_has_weights228 (f ∘ tangentChart d hd)
    (fun y => congrArg F (funext fun L => (count_tangent_symmetries d hd L y).1))
    (fun y => congrArg F (funext fun L => (count_tangent_symmetries d hd L y).2.1))
    (fun y => congrArg F (funext fun L => (count_tangent_symmetries d hd L y).2.2))

theorem modThree_nonsplit_support_le_two (d : ℕ) [NeZero d] [Fintype (SL(2, ZMod (d*3)))]
    (hd : 3 ∣ d) (t : Tangent) (ht : discriminant t ≠ 1) (F : (ℕ → ℤ) → ℤ) :
    (histogram (fun g : ↥(conjugateFinset (tangentChart d hd t)) =>
      F (fun L => count (elementaryLabels (d*3)) L 1 g.val))).toFinset.card ≤ 2 := by
  let f (y : Tangent) := F (fun L => count (elementaryLabels (d*3)) L 1 (tangentChart d hd y))
  apply le_trans (histogram_support_card_le_of_representatives _ ((smallReps t).image f) ?_)
    (Finset.card_image_le.trans (smallReps_card t))
  intro g
  obtain ⟨x,hx⟩ := mem_conjugate_iff.mp g.property
  obtain ⟨y,hy,hD,h0⟩ := conjugate_coordinates d hd t x
  obtain ⟨a,ha,hay⟩ := smallReps_cover ht hD h0
  refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
  rw [← hx, ← hy]
  exact eq_of_mem_images f hay
    (fun z => congrArg F (funext fun L => (count_tangent_symmetries d hd L z).1))
    (fun z => congrArg F (funext fun L => (count_tangent_symmetries d hd L z).2.1))
    (fun z => congrArg F (funext fun L => (count_tangent_symmetries d hd L z).2.2))

theorem modThree_split_prefix_eq_of_four_mixed_traces (d : ℕ) [NeZero d]
    [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (t : Tangent) (ht : discriminant t = 1)
    (B : ℕ) (f : Fin 4 → SL(2, ZMod (d*3)))
    (hf : HasWeights228 (histogram (packPrefix (prefixBase (Fin 4) B) ∘
      countPrefix f (tangentChart d hd t) B)))
    (he : ∀ k, 0 < k → k ≤ 4 → ∀ loc : Fin k → Fin (B+1),
      mixedLengthTrace (elementaryLabels (d*3)) (fun i => (loc i).val) (tangentChart d hd t) =
        mixedLengthTrace f (fun i => (loc i).val) (tangentChart d hd t)) :
    (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (countPrefix (elementaryLabels (d*3)) (tangentChart d hd t) B) =
      (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (countPrefix f (tangentChart d hd t) B) := by
  exact countPrefix_histogram_eq_of_four_weights228 _ _ _ B
    (modThree_split_has_weights228 d hd t ht
      (fun c => packPrefix (prefixBase (Fin 4) B) (fun i : Fin (B+1) => c i.val))) hf he

theorem modThree_split_cumulative_eq_of_four_mixed_traces (d : ℕ) [NeZero d]
    [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (t : Tangent) (ht : discriminant t = 1)
    (L : ℕ) (f : Fin 4 → SL(2, ZMod (d*3)))
    (hf : HasWeights228 (histogram (encodePair (countBase (Fin 4) L) ∘
      cumulativeProfile f (tangentChart d hd t) L)))
    (he : ∀ u v, 0 < u+v → u+v ≤ 4 →
      mixedCumulativeTrace (elementaryLabels (d*3)) L u v (tangentChart d hd t) =
        mixedCumulativeTrace f L u v (tangentChart d hd t)) :
    (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (cumulativeProfile (elementaryLabels (d*3)) (tangentChart d hd t) L) =
      (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (cumulativeProfile f (tangentChart d hd t) L) := by
  exact cumulative_histogram_eq_of_four_weights228 _ _ _ L
    (modThree_split_has_weights228 d hd t ht
      (fun c => encodePair (countBase (Fin 4) L)
        (∑ s ∈ Finset.range (L+1), c s, ∑ s ∈ Finset.range L, c s))) hf he

/-- For non-split tangents the two-value bound suffices; on the split
orbit a candidate must retain the actual fixed class sizes. -/
def ModThreeWeightContract (t : Tangent) (m : Multiset ℤ) : Prop :=
  if discriminant t = 1 then HasWeights228 m else m.toFinset.card ≤ 2

theorem modThree_prefix_eq_of_four_mixed_traces (d : ℕ) [NeZero d]
    [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (t : Tangent)
    (B : ℕ) (f : Fin 4 → SL(2, ZMod (d*3)))
    (hf : ModThreeWeightContract t (histogram (packPrefix (prefixBase (Fin 4) B) ∘
      countPrefix f (tangentChart d hd t) B)))
    (he : ∀ k, 0 < k → k ≤ 4 → ∀ loc : Fin k → Fin (B+1),
      mixedLengthTrace (elementaryLabels (d*3)) (fun i => (loc i).val) (tangentChart d hd t) =
        mixedLengthTrace f (fun i => (loc i).val) (tangentChart d hd t)) :
    (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (countPrefix (elementaryLabels (d*3)) (tangentChart d hd t) B) =
      (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (countPrefix f (tangentChart d hd t) B) := by
  by_cases ht : discriminant t = 1
  · exact modThree_split_prefix_eq_of_four_mixed_traces d hd t ht B f
      (by simpa [ModThreeWeightContract, ht] using hf) he
  · refine countPrefix_histogram_eq_of_mixed_traces _ _ _ B 2 (by decide) ?_
      (by simpa [ModThreeWeightContract, ht] using hf) ?_
    · exact modThree_nonsplit_support_le_two d hd t ht
        (fun c => packPrefix (prefixBase (Fin 4) B) (fun i : Fin (B+1) => c i.val))
    · intro k hpos hle
      exact he k hpos (hle.trans ((min_le_right _ _).trans (by decide : 2*2-1 ≤ 4)))

theorem modThree_cumulative_eq_of_four_mixed_traces (d : ℕ) [NeZero d]
    [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (t : Tangent)
    (L : ℕ) (f : Fin 4 → SL(2, ZMod (d*3)))
    (hf : ModThreeWeightContract t (histogram (encodePair (countBase (Fin 4) L) ∘
      cumulativeProfile f (tangentChart d hd t) L)))
    (he : ∀ u v, 0 < u+v → u+v ≤ 4 →
      mixedCumulativeTrace (elementaryLabels (d*3)) L u v (tangentChart d hd t) =
        mixedCumulativeTrace f L u v (tangentChart d hd t)) :
    (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (cumulativeProfile (elementaryLabels (d*3)) (tangentChart d hd t) L) =
      (Finset.univ : Finset ↥(conjugateFinset (tangentChart d hd t))).val.map
        (cumulativeProfile f (tangentChart d hd t) L) := by
  by_cases ht : discriminant t = 1
  · exact modThree_split_cumulative_eq_of_four_mixed_traces d hd t ht L f
      (by simpa [ModThreeWeightContract, ht] using hf) he
  · refine cumulative_histogram_eq_of_mixed_traces _ _ _ L 2 (by decide) ?_
      (by simpa [ModThreeWeightContract, ht] using hf) ?_
    · exact modThree_nonsplit_support_le_two d hd t ht
        (fun c => encodePair (countBase (Fin 4) L)
          (∑ s ∈ Finset.range (L+1), c s, ∑ s ∈ Finset.range L, c s))
    · intro u v hpos hle
      exact he u v hpos (hle.trans ((min_le_right _ _).trans (by decide : 2*2-1 ≤ 4)))

theorem modThree_orbitJointCount_eq_of_four_mixed_traces (d : ℕ) [NeZero d]
    [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (t : Tangent)
    (M N : GeneratingAlphabet (Fin 4) (SL(2, ZMod (d*3)))) (hM : M.letter = elementaryLabels (d*3))
    (L : ℕ) (m : ℤ) (hm : 0 < m)
    (hf : ModThreeWeightContract t (histogram (encodePair (countBase (Fin 4) L) ∘
      cumulativeProfile N.letter (tangentChart d hd t) L)))
    (he : ∀ u v, 0 < u+v → u+v ≤ 4 →
      mixedCumulativeTrace M.letter L u v (tangentChart d hd t) =
        mixedCumulativeTrace N.letter L u v (tangentChart d hd t)) :
    orbitJointCount M (tangentChart d hd t) L m = orbitJointCount N (tangentChart d hd t) L m := by
  rw [← cumulative_histogram_count_eq_orbitJointCount M _ L m hm,
    ← cumulative_histogram_count_eq_orbitJointCount N _ L m hm, hM]
  exact congrArg (fun a => a.count (m,0))
    (modThree_cumulative_eq_of_four_mixed_traces d hd t L N.letter hf (by simpa only [hM] using he))

end QMSG.SL2Tower
