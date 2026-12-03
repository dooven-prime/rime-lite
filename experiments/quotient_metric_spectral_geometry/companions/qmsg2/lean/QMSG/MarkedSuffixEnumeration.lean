import QMSG.CornerPartitionBijection

/-! Two common interfaces for marked enumeration: cuts of a primitive
cycle, and deleting one specified part of one corner colour. -/

namespace QMSG.Heisenberg

open scoped BigOperators

/-- A specified suffix is a condition on the literal rotation, not merely
on its group value. Distinct cuts give distinct words for a primitive cycle. -/
noncomputable def markedCycleSuffixEquiv (w η : List Letter) (hw : 0 < w.length)
    (hprimitive : Function.Injective fun n : Fin w.length => w.rotate n.val) :
    {n : Fin w.length // η <:+ w.rotate n.val} ≃
      {u : List Letter // List.IsRotated w u ∧ η <:+ u} := by
  refine Equiv.ofBijective (fun n => ⟨w.rotate n.val.val, ⟨n.val.val, rfl⟩, n.property⟩) ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (hprimitive (congrArg Subtype.val hab))
  · intro u
    obtain ⟨n, hn⟩ := u.property.1
    let i : Fin w.length := ⟨n % w.length, Nat.mod_lt _ hw⟩
    have he : w.rotate i.val = u.val := (List.rotate_mod w n).trans hn
    exact ⟨⟨i, he.symm ▸ u.property.2⟩, Subtype.ext he⟩

private theorem sum_parts_update (P : CornerColour → Multiset ℕ)
    (c : CornerColour) (Q : Multiset ℕ) :
    ∑ d, ((Function.update P c Q) d).sum =
      (∑ d ∈ Finset.univ.erase c, (P d).sum) + Q.sum := by
  calc
    _ = (∑ d ∈ Finset.univ.erase c, ((Function.update P c Q) d).sum) +
        ((Function.update P c Q) c).sum :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ c)).symm
    _ = _ := by
      rw [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      rw [Function.update_of_ne (Finset.mem_erase.mp hd).1]

/-- Summing a distinct-part weight amounts to selecting a colour and a part
size, then deleting a single occurrence of that size. -/
def fourCornerPartsContainingEquiv {δ r : ℕ} (c : CornerColour) (hr : 0 < r) (hle : r ≤ δ) :
    {P : FourCornerParts δ // r ∈ P.val c} ≃ FourCornerParts (δ - r) where
  toFun P := by
    let S := P.val.val
    have hmem : r ∈ S c := P.property
    refine ⟨Function.update S c ((S c).erase r), ?_, ?_⟩
    · intro d a ha
      by_cases hd : d = c
      · subst d
        rw [Function.update_self] at ha
        exact P.val.property.1 c a (Multiset.erase_subset _ _ ha)
      · rw [Function.update_of_ne hd] at ha
        exact P.val.property.1 d a ha
    · rw [sum_parts_update]
      have horig := Finset.sum_erase_add Finset.univ (fun d => (S d).sum) (Finset.mem_univ c)
      have hsum : ∑ d, (S d).sum = δ := P.val.property.2
      have he := congrArg Multiset.sum (Multiset.cons_erase hmem)
      rw [Multiset.sum_cons] at he
      omega
  invFun P := by
    let S := P.val
    refine ⟨⟨Function.update S c (r ::ₘ S c), ?_, ?_⟩, ?_⟩
    · intro d a ha
      by_cases hd : d = c
      · subst d
        rw [Function.update_self, Multiset.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hr
        · exact P.property.1 c a ha
      · rw [Function.update_of_ne hd] at ha
        exact P.property.1 d a ha
    · rw [sum_parts_update, Multiset.sum_cons]
      have h := Finset.sum_erase_add Finset.univ (fun d => (S d).sum) (Finset.mem_univ c)
      have hsum : ∑ d, (S d).sum = δ - r := P.property.2
      omega
    · simp
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    funext d
    by_cases hd : d = c
    · subst d
      change Function.update (Function.update P.val.val c ((P.val.val c).erase r)) c
        (r ::ₘ Function.update P.val.val c ((P.val.val c).erase r) c) c = _
      simp only [Function.update_self, Multiset.cons_erase P.property]
    · change Function.update (Function.update P.val.val c ((P.val.val c).erase r)) c _ d = _
      simp only [Function.update_of_ne hd]
  right_inv P := by
    apply Subtype.ext
    funext d
    by_cases hd : d = c
    · subst d
      change Function.update (Function.update P.val c (r ::ₘ P.val c)) c
        ((Function.update P.val c (r ::ₘ P.val c) c).erase r) c = _
      simp only [Function.update_self, Multiset.erase_cons_head]
    · change Function.update (Function.update P.val c (r ::ₘ P.val c)) c _ d = _
      simp only [Function.update_of_ne hd]

end QMSG.Heisenberg
