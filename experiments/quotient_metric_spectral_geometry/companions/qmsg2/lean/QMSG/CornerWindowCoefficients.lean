import QMSG.CornerOffsetCoefficients
import QMSG.CornerSuffixWindows
import QMSG.TruncatedCoefficients

/-! The window count is the truncated product of the permitted offset
factors. Internal windows remove required parts; the boundary retains
the cumulative south-letter budget. -/

namespace QMSG.Heisenberg

open scoped BigOperators
open CornerColour

abbrev CornerKey := CornerColour × ℕ

def windowBlocked (i a x : ℕ) : CornerKey → Bool
  | (westNorth, r) => decide (x < i - r ∧ i - r < x + a)
  | (westSouth, r) => decide (x < r ∧ r < x + a)
  | _ => false

def windowKeys (i a x : ℕ) : Finset CornerKey :=
  ((Finset.univ : Finset CornerColour) ×ˢ interiorOffsets i).filter
    fun p => windowBlocked i a x p = false

def windowZeros (i a x : ℕ) (F : CornerColour → ℕ → ℕ) : Prop :=
  ∀ p : CornerKey, windowBlocked i a x p = true → F p.1 p.2 = 0

def southTag (track : Bool) : CornerKey → ℕ
  | (eastSouth, _) | (westSouth, _) => if track then 1 else 0
  | _ => 0

def WindowPopulations (i a x d : ℕ) (track : Bool) (cap : ℕ) :=
  {F : CornerSlots i d // windowZeros i a x F.val ∧
    (if track then interiorSouth i F.val else 0) ≤ cap}

noncomputable def windowCoefficient (i a x d : ℕ) (track : Bool) (cap : ℕ) :=
  Truncated.coefficient Prod.snd (southTag track)
    ((windowKeys i a x).toList.filter fun p => decide (p.2 ≤ d)) d cap

private theorem mem_windowKeys {i a x : ℕ} {p : CornerKey} :
    p ∈ windowKeys i a x ↔ p.2 ∈ interiorOffsets i ∧ windowBlocked i a x p = false := by
  simp [windowKeys]

private theorem positive_windowKeys {i a x : ℕ} {p : CornerKey} (hp : p ∈ windowKeys i a x) :
    0 < p.2 :=
  (Finset.mem_Ioo.mp (mem_windowKeys.mp hp).1).1

private theorem windowZeros_iff {i a x : ℕ} (hbound : x + a ≤ i) (F : CornerColour → ℕ → ℕ) :
    windowZeros i a x F ↔
      ∀ r, x < r → r < x + a → F westNorth (i - r) = 0 ∧ F westSouth r = 0 := by
  constructor
  · intro hz r hr hri
    refine ⟨hz (westNorth, i - r) ?_, hz (westSouth, r) ?_⟩
    · simp [windowBlocked, show i - (i - r) = r by omega, hr, hri]
    · simp [windowBlocked, hr, hri]
  · intro hz p hp
    rcases p with ⟨c, r⟩
    cases c
    · simp [windowBlocked] at hp
    · simp [windowBlocked] at hp
    · simp only [windowBlocked, decide_eq_true_eq] at hp
      have hr : i - (i - r) = r := by omega
      simpa only [hr] using (hz _ hp.1 hp.2).1
    · simp only [windowBlocked, decide_eq_true_eq] at hp
      exact (hz _ hp.1 hp.2).2

private theorem sum_allowed_eq_full {i a x : ℕ} (f : CornerKey → ℕ)
    (hz : ∀ p, p ∉ windowKeys i a x → f p = 0) :
    (∑ p ∈ windowKeys i a x, f p) =
      ∑ p ∈ (Finset.univ : Finset CornerColour) ×ˢ interiorOffsets i, f p := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  exact hz p hp

private theorem sum_southTag (i : ℕ) (track : Bool) (F : CornerColour → ℕ → ℕ) :
    (∑ p ∈ (Finset.univ : Finset CornerColour) ×ˢ interiorOffsets i,
      southTag track p * F p.1 p.2) = if track then interiorSouth i F else 0 := by
  rw [Finset.sum_product, sum_corner_colours]
  cases track
  · simp [southTag]
  · simp [southTag, interiorSouth, sum_interior_reflect i (F westSouth)]

private theorem windowSupport_iff {i a x : ℕ} (F : CornerColour → ℕ → ℕ) :
    (∀ p : CornerKey, p ∉ windowKeys i a x → F p.1 p.2 = 0) ↔
      (∀ c r, r ∉ interiorOffsets i → F c r = 0) ∧ windowZeros i a x F := by
  refine ⟨fun hf => ⟨?_, ?_⟩, fun ⟨ho, hz⟩ p hp => ?_⟩
  · intro c r hr
    exact hf (c, r) (fun h => hr (mem_windowKeys.mp h).1)
  · intro p h
    exact hf p (fun h' => Bool.noConfusion (h.symm.trans (mem_windowKeys.mp h').2))
  · by_cases h : p.2 ∈ interiorOffsets i
    · apply hz
      cases hb : windowBlocked i a x p
      · exact (hp (mem_windowKeys.mpr ⟨h, hb⟩)).elim
      · rfl
    · exact ho p.1 p.2 h

def windowPopulationsEquiv {i a x d : ℕ} {track : Bool} {cap : ℕ} :
    WindowPopulations i a x d track cap ≃
      Truncated.Assignments (windowKeys i a x) Prod.snd (southTag track) d cap where
  toFun F := by
    let f : CornerKey → ℕ := fun p => F.val.val p.1 p.2
    have hs := (windowSupport_iff F.val.val).2 ⟨F.val.property.1, F.property.1⟩
    refine ⟨f, hs, ?_, ?_⟩
    · rw [sum_allowed_eq_full _ (fun p hp => by simp [f, hs p hp])]
      exact (slotWeight_eq_key_sum i F.val.val).symm.trans F.val.property.2
    · rw [sum_allowed_eq_full _ (fun p hp => by simp [f, hs p hp]), sum_southTag]
      exact F.property.2
  invFun f := by
    let F : CornerColour → ℕ → ℕ := fun c r => f.val (c, r)
    have h := (windowSupport_iff F).1 f.property.1
    refine ⟨⟨F, h.1, ?_⟩, h.2, ?_⟩
    · rw [slotWeight_eq_key_sum, ← sum_allowed_eq_full _ (fun p hp =>
        by simp [F, f.property.1 p hp])]
      exact f.property.2.1
    · rw [← sum_southTag i track F, ← sum_allowed_eq_full _ (fun p hp =>
        by simp [F, f.property.1 p hp])]
      exact f.property.2.2
  left_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl

theorem card_windowPopulations (i a x d : ℕ) (track : Bool) (cap : ℕ) :
    Nat.card (WindowPopulations i a x d track cap) = windowCoefficient i a x d track cap := by
  rw [Nat.card_congr windowPopulationsEquiv]
  unfold windowCoefficient
  rw [Truncated.coefficient_filter_weights _ _ _ d d cap le_rfl]
  have h := Truncated.card_assignments_eq_coefficient Prod.snd (southTag track)
    (windowKeys i a x).toList (Finset.nodup_toList _)
    (fun p hp => positive_windowKeys (Finset.mem_toList.mp hp)) d cap
  simpa only [Finset.toList_toFinset] using h

/-- If the degree already bounds the permitted south count, no
second coordinate is needed for coefficient extraction. -/
theorem windowCoefficient_untracked_of_degree_le (i a x d cap : ℕ) (hd : d ≤ cap) :
    windowCoefficient i a x d true cap = windowCoefficient i a x d false 0 := by
  rw [← card_windowPopulations, ← card_windowPopulations]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro F
  change (windowZeros i a x F.val ∧ interiorSouth i F.val ≤ cap) ↔
    (windowZeros i a x F.val ∧ 0 ≤ 0)
  have hs := interior_populations_le_defect F
  simp [show interiorSouth i F.val ≤ cap by omega]

private theorem finiteCornerSlots (i d : ℕ) : Finite (CornerSlots i d) := by
  have he : CornerSlots i d ≃ WindowPopulations i 0 0 d false 0 :=
    (Equiv.subtypeUnivEquiv fun F : CornerSlots i d =>
      show windowZeros i 0 0 F.val ∧ 0 ≤ 0 from
        ⟨by rintro ⟨c, r⟩; cases c <;> simp [windowBlocked], Nat.le_refl 0⟩).symm
  let : Finite (Truncated.Assignments (windowKeys i 0 0) Prod.snd (southTag false) d 0) :=
    Truncated.finiteAssignments (fun _ hp => positive_windowKeys hp)
  exact Finite.of_equiv _ (he.trans windowPopulationsEquiv).symm

noncomputable def westSouthWindowCoefficient (i j δ a b x : ℕ) : ℕ :=
  if x = 0 then
    if b ≤ j then windowCoefficient i a 0 δ true (j - b) else 0
  else if x * b ≤ δ then windowCoefficient i a x (δ - x * b) false 0 else 0

private theorem window_required_cost_le {i j δ a b x : ℕ} {F : CornerSlots i δ}
    (h : WestSouthOffsetWindow F j a b x) (hx : 0 < x) (ha : 0 < a) :
    x * b ≤ δ := by
  have hi : x ∈ interiorOffsets i := Finset.mem_Ioo.mpr ⟨hx, by have := h.1; omega⟩
  have hb := h.2.2
  rw [if_neg hx.ne'] at hb
  refine (Nat.mul_le_mul_left x hb).trans ?_
  exact (Finset.single_le_sum (f := fun (p : CornerKey) => p.2 * F.val p.1 p.2) (a := (westSouth, x))
    (fun _ _ => Nat.zero_le _) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩)).trans_eq
    ((slotWeight_eq_key_sum i F.val).symm.trans F.property.2)

/-- At an internal endpoint the required west-south parts are removed
without changing any forbidden coordinate. At the boundary they are
accounted for by the residual south capacity instead. -/
theorem card_westSouthWindow (i j δ a b x : ℕ) (ha : 0 < a) (hx : x + a ≤ i) :
    Nat.card {F : CornerSlots i δ // WestSouthOffsetWindow F j a b x} =
      westSouthWindowCoefficient i j δ a b x := by
  by_cases hzero : x = 0
  · subst x
    by_cases hb : b ≤ j
    · have E : {F : CornerSlots i δ // WestSouthOffsetWindow F j a b 0} ≃
          WindowPopulations i a 0 δ true (j - b) :=
        Equiv.subtypeEquivRight (fun F => by
          simp only [WestSouthOffsetWindow, if_true]
          rw [← windowZeros_iff hx, and_iff_right hx]
          exact ⟨fun ⟨hz, hc⟩ => ⟨hz, by omega⟩, fun ⟨hz, hc⟩ => ⟨hz, by omega⟩⟩)
      simpa [westSouthWindowCoefficient, hb] using
        (Nat.card_congr E).trans (card_windowPopulations i a 0 δ true (j - b))
    · let : IsEmpty {F : CornerSlots i δ // WestSouthOffsetWindow F j a b 0} :=
        ⟨fun F => by have h := F.property.2.2; simp at h; omega⟩
      simp [westSouthWindowCoefficient, hb]
  · have hpos : 0 < x := Nat.pos_of_ne_zero hzero
    by_cases hcost : x * b ≤ δ
    · have hr : x ∈ interiorOffsets i := Finset.mem_Ioo.mpr ⟨hpos, by omega⟩
      let E := cornerSlotsRequiredOffsetEquiv (b := b) westSouth hr hcost
      have hZ (F : {F : CornerSlots i δ // b ≤ F.val westSouth x}) :
          windowZeros i a x (E F).val ↔ windowZeros i a x F.val.val := by
        have h := cornerSlotsRequiredOffset_avoids_iff westSouth hr hcost F
          {p | windowBlocked i a x p = true} (by simp [windowBlocked])
        constructor
        · intro hz
          rintro ⟨c, r⟩ hp
          exact (h.mp (fun d s hh => hz (d, s) hh)) c r hp
        · intro hz
          rintro ⟨c, r⟩ hp
          exact (h.mpr (fun d s hh => hz (d, s) hh)) c r hp
      have E₁ : {F : CornerSlots i δ // WestSouthOffsetWindow F j a b x} ≃
          {F : {F : CornerSlots i δ // b ≤ F.val westSouth x} // windowZeros i a x F.val.val} :=
        { toFun := fun F => ⟨⟨F.val, by simpa only [if_neg hzero] using F.property.2.2⟩,
            (windowZeros_iff hx F.val.val).2 F.property.2.1⟩
          invFun := fun F => ⟨F.val.val, hx, (windowZeros_iff hx F.val.val.val).1 F.property,
            by simpa only [if_neg hzero] using F.val.property⟩
          left_inv := fun F => Subtype.ext rfl
          right_inv := fun F => Subtype.ext (Subtype.ext rfl) }
      have E₂ : {F : {F : CornerSlots i δ // b ≤ F.val westSouth x} // windowZeros i a x F.val.val} ≃
          WindowPopulations i a x (δ - x * b) false 0 :=
        Equiv.subtypeEquiv E (fun F => by simpa only [Bool.false_eq_true, if_false, le_refl, and_true]
          using (hZ F).symm)
      simpa [westSouthWindowCoefficient, hzero, hcost] using
        (Nat.card_congr (E₁.trans E₂)).trans (card_windowPopulations i a x (δ - x * b) false 0)
    · let : IsEmpty {F : CornerSlots i δ // WestSouthOffsetWindow F j a b x} :=
        ⟨fun F => hcost (window_required_cost_le F.property hpos ha)⟩
      simp [westSouthWindowCoefficient, hzero, hcost]

/-- Literal marked suffix words, with their unique canonical cycle, are
counted by summing the per-abscissa truncated coefficients. -/
theorem card_westSouthStratum_eq_coefficients {i j δ a b : ℕ}
    (hi : δ < i) (hj : δ < j) (ha : 0 < a) :
    Nat.card (Σ G : AdmissibleLiteralCorners i j δ,
      {u : List Letter // List.IsRotated (rootedCornerWord G.val) u ∧ westSouthSuffix a b <:+ u}) =
      if a ≤ i then ∑ x ∈ Finset.range (i - a + 1), westSouthWindowCoefficient i j δ a b x else 0 := by
  classical
  rw [Nat.card_congr (westSouthStratumEquivOffsetWindows hi hj a b ha)]
  by_cases hb : a ≤ i
  · rw [if_pos hb]
    let X := Finset.range (i - a + 1)
    have E : (Σ F : CornerSlots i δ, {x : ℕ // WestSouthOffsetWindow F j a b x}) ≃
        (Σ x : X, {F : CornerSlots i δ // WestSouthOffsetWindow F j a b x.val}) :=
      { toFun := fun ⟨F, x, hx⟩ => ⟨⟨x, Finset.mem_range.mpr (by have := hx.1; omega)⟩, ⟨F, hx⟩⟩
        invFun := fun ⟨x, F, h⟩ => ⟨F, x.val, h⟩
        left_inv := by rintro ⟨F, x, h⟩; rfl
        right_inv := by rintro ⟨⟨x, hx⟩, F, h⟩; rfl }
    rw [Nat.card_congr E]
    let := finiteCornerSlots i δ
    let inst (x : X) : Fintype {F : CornerSlots i δ // WestSouthOffsetWindow F j a b x.val} :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    change (∑ x : X, Fintype.card {F : CornerSlots i δ // WestSouthOffsetWindow F j a b x.val}) = _
    rw [← Finset.sum_coe_sort X (fun x => westSouthWindowCoefficient i j δ a b x)]
    apply Finset.sum_congr rfl
    intro x _
    exact Nat.card_eq_fintype_card.symm.trans
      (card_westSouthWindow i j δ a b x ha (by have := Finset.mem_range.mp x.property; omega))
  · rw [if_neg hb]
    let : IsEmpty (Σ F : CornerSlots i δ, {x : ℕ // WestSouthOffsetWindow F j a b x}) :=
      ⟨fun F => hb (by have := F.2.property.1; omega)⟩
    simp

end QMSG.Heisenberg
