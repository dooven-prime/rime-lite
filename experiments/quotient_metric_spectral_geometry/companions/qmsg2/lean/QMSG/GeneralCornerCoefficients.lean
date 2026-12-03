import QMSG.CornerWindowCoefficients
import QMSG.AxialExtremalMultiplicity
import QMSG.GeodesicDefectDichotomy
import Mathlib.Logic.Equiv.List

namespace QMSG.Heisenberg

open Letter
open scoped BigOperators

def ClosedSuffixWords (i j δ a b : ℕ) :=
  {w : List Letter // HasCounts 0 0 i j w ∧ area w = (i : ℤ) * j - δ ∧
    westSouthSuffix a b <:+ w}

private theorem HasCounts.of_perm {a b u v : ℕ} {s t : List Letter}
    (h : HasCounts a b u v s) (hp : s.Perm t) : HasCounts a b u v t := by
  unfold HasCounts at *
  simpa only [← hp.count_eq] using h

theorem rootedCorner_counts_area {i j δ : ℕ} (G : AdmissibleLiteralCorners i j δ) :
    HasCounts 0 0 i j (rootedCornerWord G.val) ∧
      area (rootedCornerWord G.val) = (i : ℤ) * j - δ := by
  have hf := (fillVerticalGaps_roundtrip horizontalLetter (cornerTape i) G.val.val
    (cornerTape_is_horizontal i)).1
  change (rootedCornerWord G.val).filter horizontalLetter = cornerTape i at hf
  have he := congrArg (List.count xp) hf
  have hw := congrArg (List.count xm) hf
  rw [List.count_filter (show horizontalLetter xp = true from rfl)] at he
  rw [List.count_filter (show horizontalLetter xm = true from rfl)] at hw
  simp [cornerTape, List.count_append, List.count_replicate] at he hw
  have h := G.property
  change (rootedCornerWord G.val).count yp = j ∧ (rootedCornerWord G.val).count ym = j ∧
    (i : ℤ) * j - area (rootedCornerWord G.val) = δ at h
  exact ⟨by simpa [HasCounts] using ⟨he, hw, h.1, h.2.1⟩, by linarith [h.2.2]⟩

private noncomputable def markedStratumEquivClosedSuffix {i j δ a b : ℕ}
    (hi : δ < i) (hj : δ < j) :
    (Σ G : AdmissibleLiteralCorners i j δ,
      {w : List Letter // List.IsRotated (rootedCornerWord G.val) w ∧ westSouthSuffix a b <:+ w}) ≃
      ClosedSuffixWords i j δ a b := by
  let E := rootedVerticalGapsEquivTapeWords i (by omega)
  refine Equiv.ofBijective (fun ⟨G, w⟩ => ?_) ⟨?_, ?_⟩
  · refine ⟨w.val, ?_⟩
    have h := rootedCorner_counts_area G
    obtain ⟨hx, hy⟩ := counts_xy h.1
    have hc := closed_rotation_preserves_coordinates w.property.1 (by simpa using hx) (by simpa using hy)
    exact ⟨h.1.of_perm w.property.1.perm, hc.2.2.trans h.2, w.property.2⟩
  · rintro ⟨G, w⟩ ⟨H, v⟩ he
    have hw : w.val = v.val := congrArg Subtype.val he
    have hr : List.IsRotated (rootedCornerWord G.val) (rootedCornerWord H.val) :=
      w.property.1.trans (hw ▸ v.property.1.symm)
    have hG : G = H := Subtype.ext (E.injective (canonicalTapeWord_unique_rotation (E G.val) (E H.val) hr))
    subst H
    exact congrArg (Sigma.mk G) (Subtype.ext hw)
  · intro w
    obtain ⟨hx, hy⟩ := counts_xy w.property.1
    have hpos : 0 < w.val.count xp := by have h := w.property.1.1; omega
    have hd : (w.val.count xp : ℤ) * w.val.count yp - area w.val < w.val.count yp := by
      rw [w.property.1.1, w.property.1.2.2.1, w.property.2.1]
      simp only [Nat.zero_add]
      omega
    have hex : ∃ G : RootedVerticalGaps (w.val.count xp), List.IsRotated w.val (rootedCornerWord G) := by
      obtain ⟨G, hG, _⟩ := lowDefect_has_unique_rooted_gaps w.val
        (by simpa using hx) (by simpa using hy) hpos hd
      exact ⟨G, hG.1⟩
    rw [show w.val.count xp = i by simpa using w.property.1.1] at hex
    obtain ⟨G, hG⟩ := hex
    have hwA := (closed_rotation_preserves_coordinates hG (by simpa using hx) (by simpa using hy)).2.2
    have hc := w.property.1.of_perm hG.perm
    let G' : AdmissibleLiteralCorners i j δ :=
      ⟨G, hc.2.2.1.trans (Nat.zero_add _), hc.2.2.2,
        by change (i : ℤ) * j - area (rootedCornerWord G) = δ
           rw [hwA, w.property.2.1]; ring⟩
    exact ⟨⟨G', ⟨w.val, hG.symm, w.property.2.2⟩⟩, Subtype.ext rfl⟩

noncomputable def positiveWestCoefficient (i j δ a b : ℕ) : ℕ :=
  if a ≤ i then ∑ x ∈ Finset.range (i - a + 1), westSouthWindowCoefficient i j δ a b x else 0

noncomputable def generalCornerCoefficient (i j δ a b : ℕ) : ℕ :=
  if a = 0 then
    if b = 0 then 2 * (i + j) * windowCoefficient i 0 0 δ false 0
    else positiveWestCoefficient j i δ b 0
  else positiveWestCoefficient i j δ a b

private theorem card_positiveWest {i j δ a b : ℕ} (hi : δ < i) (hj : δ < j) (ha : 0 < a) :
    Nat.card (ClosedSuffixWords i j δ a b) = positiveWestCoefficient i j δ a b :=
  (Nat.card_congr (markedStratumEquivClosedSuffix hi hj).symm).trans
    (card_westSouthStratum_eq_coefficients hi hj ha)

private theorem quarterTurn_coordinates (w : List Letter) :
    x (w.map quarterTurn) = -y w ∧ y (w.map quarterTurn) = x w ∧
      area (w.map quarterTurn) = area w - x w * y w := by
  induction w with
  | nil => simp
  | cons c w ih =>
    obtain ⟨hx, hy, ha⟩ := ih
    simp only [List.map_cons, x_cons, y_cons, area_cons, hx, hy, ha]
    cases c <;> simp [quarterTurn, dx, dy] <;> ring_nf <;> simp

private theorem westToSouth {i j δ b : ℕ} :
    Nat.card (ClosedSuffixWords j i δ b 0) = Nat.card (ClosedSuffixWords i j δ 0 b) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.listEquivOfEquiv quarterTurn) ?_
  intro w
  change (HasCounts 0 0 j i w ∧ area w = (j : ℤ) * i - δ ∧ westSouthSuffix b 0 <:+ w) ↔
    HasCounts 0 0 i j (w.map quarterTurn) ∧ area (w.map quarterTurn) = (i : ℤ) * j - δ ∧
      westSouthSuffix 0 b <:+ w.map quarterTurn
  have hcounts : HasCounts 0 0 j i w ↔ HasCounts 0 0 i j (w.map quarterTurn) := by
    have hcount (c : Letter) : (w.map quarterTurn).count c = w.count (quarterTurn.symm c) := by
      simpa using List.count_map_of_injective w quarterTurn quarterTurn.injective (quarterTurn.symm c)
    simp only [HasCounts, hcount, Nat.zero_add]
    simp only [quarterTurn, Equiv.coe_fn_symm_mk]
    tauto
  have hs : westSouthSuffix b 0 <:+ w ↔ westSouthSuffix 0 b <:+ w.map quarterTurn := by
    have he : (westSouthSuffix b 0).map quarterTurn = westSouthSuffix 0 b := by
      simp [westSouthSuffix, quarterTurn]
    rw [← he]
    exact (List.suffix_map_iff_of_injective quarterTurn.injective).symm
  rw [← hcounts, ← hs]
  apply and_congr_right
  intro h
  obtain ⟨hx, hy⟩ := counts_xy h
  rw [(quarterTurn_coordinates w).2.2, hx, hy]
  simp [mul_comm]

private theorem card_emptySuffix {i j δ : ℕ} (hi : δ < i) (hj : δ < j) :
    Nat.card (ClosedSuffixWords i j δ 0 0) =
      2 * (i + j) * windowCoefficient i 0 0 δ false 0 := by
  let E := rootedVerticalGapsEquivTapeWords i (by omega)
  let T := fun G : AdmissibleLiteralCorners i j δ =>
    {w : List Letter // List.IsRotated (rootedCornerWord G.val) w ∧ westSouthSuffix 0 0 <:+ w}
  have e (G : AdmissibleLiteralCorners i j δ) : T G ≃ Fin (2 * (i + j)) := by
    let R := canonicalTapeSuffixEquiv (E G.val) (westSouthSuffix 0 0)
    have hh : (rootedCornerWord G.val).length = 2 * (i + j) := by
      simpa using fixed_counts_length (rootedCorner_counts_area G).1
    refine R.symm.trans ((Equiv.subtypeUnivEquiv fun _ => ?_).trans (finCongr hh))
    simp [westSouthSuffix]
  rw [Nat.card_congr (markedStratumEquivClosedSuffix hi hj).symm]
  change Nat.card (Σ G, T G) = _
  rw [Nat.card_congr (Equiv.sigmaEquivProdOfEquiv e), Nat.card_prod, Nat.card_fin, mul_comm]
  have h : CornerSlots i δ ≃ WindowPopulations i 0 0 δ false 0 :=
    (Equiv.subtypeUnivEquiv fun F : CornerSlots i δ =>
      show windowZeros i 0 0 F.val ∧ 0 ≤ 0 from
        ⟨by rintro ⟨c, r⟩; cases c <;> simp [windowBlocked], Nat.le_refl 0⟩).symm
  rw [Nat.card_congr ((admissibleLiteralCornersEquivOffsets hi hj).trans h), card_windowPopulations]

theorem card_closedSuffixWords_eq_generalCoefficient {i j δ a b : ℕ}
    (hi : δ < i) (hj : δ < j) :
    Nat.card (ClosedSuffixWords i j δ a b) = generalCornerCoefficient i j δ a b := by
  unfold generalCornerCoefficient
  split
  · rename_i ha
    subst a
    split
    · rename_i hb
      subst b
      exact card_emptySuffix hi hj
    · rename_i hb
      exact westToSouth.symm.trans (card_positiveWest hj hi (Nat.pos_of_ne_zero hb))
  · rename_i ha
    exact card_positiveWest hi hj (Nat.pos_of_ne_zero ha)

end QMSG.Heisenberg
