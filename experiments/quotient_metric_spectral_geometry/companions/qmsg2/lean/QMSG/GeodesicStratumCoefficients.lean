import QMSG.GeneralCornerCoefficients
import QMSG.MonotoneGeodesicCoefficients

namespace QMSG.Heisenberg

open Letter

private theorem closure_counts_iff (w : List Letter) (a b u v : ℕ) :
    HasCounts 0 0 (a + u) (b + v) (w ++ westSouthSuffix a b) ↔ HasCounts a b u v w := by
  simp [HasCounts, westSouthSuffix, List.count_append, List.count_replicate]
  omega

private theorem closure_area (w : List Letter) (a b : ℕ) (hx : x w = a) :
    area (w ++ westSouthSuffix a b) = area w := by
  simp [westSouthSuffix, area_append, x_replicate, y_replicate, area_replicate, dx, dy, hx]

private noncomputable def stratumClosureEquiv (a b u v δ : ℕ) :
    IntegerCountStratum a b u v ((a + u : ℤ) * (b + v) - δ) ≃
      ClosedSuffixWords (a + u) (b + v) δ a b := by
  refine Equiv.ofBijective (fun w => ⟨w.val ++ westSouthSuffix a b, ?_⟩) ⟨?_, ?_⟩
  · exact ⟨(closure_counts_iff _ _ _ _ _).2 w.property.1,
      by push_cast; rw [closure_area _ _ _ (counts_xy w.property.1).1, w.property.2],
      List.suffix_append _ _⟩
  · intro w v h
    exact Subtype.ext (List.append_left_injective _ (congrArg Subtype.val h))
  · intro W
    obtain ⟨w, hw⟩ := W.property.2.2
    have hc := (closure_counts_iff w a b u v).1 (hw.symm ▸ W.property.1)
    have ha := W.property.2.1
    rw [← hw, closure_area _ _ _ (counts_xy hc).1] at ha
    refine ⟨⟨w, hc, by push_cast at ha; exact ha⟩, Subtype.ext hw⟩

private def reverseStratum (a b u v : ℕ) (A : ℤ) :
    IntegerCountStratum a b u v A ≃ IntegerCountStratum a b u v ((a : ℤ) * b - A) where
  toFun w := ⟨w.val.reverse, by simpa [HasCounts] using w.property.1, by
    obtain ⟨hx, hy⟩ := counts_xy w.property.1
    rw [area_reverse, hx, hy, w.property.2]⟩
  invFun w := ⟨w.val.reverse, by simpa [HasCounts] using w.property.1, by
    obtain ⟨hx, hy⟩ := counts_xy w.property.1
    rw [area_reverse, hx, hy, w.property.2]
    ring⟩
  left_inv w := Subtype.ext (List.reverse_reverse _)
  right_inv w := Subtype.ext (List.reverse_reverse _)

noncomputable def geodesicStratumCoefficient (a b u v : ℕ) (A : ℤ) : ℕ :=
  if u = 0 then monotoneCoefficient (a + b + 2 * v) a (b + v) v A
  else if v = 0 then monotoneCoefficient (b + a + 2 * u) b (a + u) u ((a : ℤ) * b - A)
  else generalCornerCoefficient (a + u) (b + v)
    (((a + u : ℤ) * (b + v) - max A ((a : ℤ) * b - A)).toNat) a b

/-- The two branches count the same intrinsic strata of literal words.
For a double-reverse stratum, shortestness supplies strict defect. -/
theorem card_geodesicStratum_eq_coefficient (m : ℕ) [NeZero m]
    (a b u v : ℕ) (A : ℤ)
    (hband : (a : ℤ) * b - (a + u : ℤ) * (b + v) ≤ A ∧ A ≤ (a + u : ℤ) * (b + v))
    (hgeo : ∀ w : IntegerCountStratum a b u v A,
      w.val.length = (finiteAlphabet m).wordLength (finiteValue m w.val)) :
    Nat.card (IntegerCountStratum a b u v A) = geodesicStratumCoefficient a b u v A := by
  unfold geodesicStratumCoefficient
  split
  · rename_i he
    subst u
    exact card_horizontalMonotone a b v A
  · rename_i hu
    split
    · rename_i he
      subst v
      exact card_verticalMonotone a b u A
    · rename_i hv
      obtain ⟨w, hc, hA⟩ := (fixed_counts_area_iff a b u v A).2 hband
      have hdef := geodesic_double_reverse_low_defect m w (hgeo ⟨w, hc, hA⟩) hc
        (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)
      dsimp only at hdef
      rw [hA] at hdef
      let D := (a + u : ℤ) * (b + v) - max A ((a : ℤ) * b - A)
      let δ := D.toNat
      have h0 : (δ : ℤ) = D := Int.toNat_of_nonneg hdef.1
      have hi : δ < a + u := by
        have h := hdef.2.1
        change D < (a + u : ℤ) at h
        omega
      have hj : δ < b + v := by
        have h := hdef.2.2
        change D < (b + v : ℤ) at h
        omega
      have hC : max A ((a : ℤ) * b - A) = (a + u : ℤ) * (b + v) - δ := by
        rw [h0]
        dsimp [D]
        ring
      have hcard := (Nat.card_congr (stratumClosureEquiv a b u v δ)).trans
        (card_closedSuffixWords_eq_generalCoefficient (a := a) (b := b) hi hj)
      by_cases h : (a : ℤ) * b - A ≤ A
      · rw [max_eq_left h] at hC
        exact (congrArg (fun C => Nat.card (IntegerCountStratum a b u v C)) hC).trans hcard
      · rw [max_eq_right (by omega)] at hC
        exact (Nat.card_congr (reverseStratum a b u v A)).trans
          ((congrArg (fun C => Nat.card (IntegerCountStratum a b u v C)) hC).trans hcard)

end QMSG.Heisenberg
