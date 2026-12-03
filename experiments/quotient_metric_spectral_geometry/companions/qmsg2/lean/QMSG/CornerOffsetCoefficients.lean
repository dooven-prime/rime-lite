import QMSG.CornerPartitionBijection

/-! Exact coefficient shifting in the finite offset model, independent
of a formal power series library or a particular knapsack program. -/

namespace QMSG.Heisenberg

open scoped BigOperators

private abbrev OffsetKey := CornerColour × ℕ

private def setOffset (p : OffsetKey) (n : ℕ) (S : CornerColour → ℕ → ℕ) :
    CornerColour → ℕ → ℕ :=
  fun c r => if (c, r) = p then n else S c r

theorem slotWeight_eq_key_sum (i : ℕ) (S : CornerColour → ℕ → ℕ) :
    slotWeight i S =
      ∑ p ∈ (Finset.univ : Finset CornerColour) ×ˢ interiorOffsets i, p.2 * S p.1 p.2 := by
  rw [Finset.sum_product]
  rfl

private theorem slotWeight_setOffset {i : ℕ} (p : OffsetKey) (hp : p.2 ∈ interiorOffsets i)
    (n : ℕ) (S : CornerColour → ℕ → ℕ) :
    slotWeight i (setOffset p n S) + p.2 * S p.1 p.2 = slotWeight i S + p.2 * n := by
  let B := (Finset.univ : Finset CornerColour) ×ˢ interiorOffsets i
  have hmem : p ∈ B := Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩
  have hold := Finset.sum_erase_add B (fun q : OffsetKey => q.2 * S q.1 q.2) hmem
  have hnew := Finset.sum_erase_add B (fun q : OffsetKey => q.2 * setOffset p n S q.1 q.2) hmem
  have he : ∑ q ∈ B.erase p, q.2 * setOffset p n S q.1 q.2 =
      ∑ q ∈ B.erase p, q.2 * S q.1 q.2 := by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [setOffset, (Finset.mem_erase.mp hq).1, if_false]
  rw [he] at hnew
  simp only [setOffset, Prod.mk.eta, if_true] at hnew
  simp only [slotWeight_eq_key_sum]
  change (∑ q ∈ B, q.2 * setOffset p n S q.1 q.2) + p.2 * S p.1 p.2 =
    (∑ q ∈ B, q.2 * S q.1 q.2) + p.2 * n
  simp only [setOffset, Prod.mk.eta]
  omega

private theorem setOffset_zero_outside {i δ : ℕ} (S : CornerSlots i δ)
    (p : OffsetKey) (hp : p.2 ∈ interiorOffsets i) (n : ℕ) :
    ∀ c r, r ∉ interiorOffsets i → setOffset p n S.val c r = 0 := by
  intro c r hr
  have hn : (c, r) ≠ p := by
    intro he
    have hs : r = p.2 := congrArg Prod.snd he
    exact hr (by rw [hs]; exact hp)
  simp only [setOffset, hn, if_false, S.property.1 c r hr]

/-- Requiring b parts of offset r of one specified colour shifts the
defect by r*b. The two maps literally subtract or add those b parts. -/
def cornerSlotsRequiredOffsetEquiv {i δ r b : ℕ} (c : CornerColour)
    (hr : r ∈ interiorOffsets i) (hbr : r * b ≤ δ) :
    {S : CornerSlots i δ // b ≤ S.val c r} ≃ CornerSlots i (δ - r * b) where
  toFun S := by
    refine ⟨setOffset (c, r) (S.val.val c r - b) S.val.val,
      setOffset_zero_outside S.val (c, r) hr _, ?_⟩
    have hm := slotWeight_setOffset (c, r) hr (S.val.val c r - b) S.val.val
    have hb := Nat.mul_le_mul_left r S.property
    simp only [S.val.property.2, Nat.mul_sub_left_distrib] at hm
    omega
  invFun S := by
    refine ⟨⟨setOffset (c, r) (S.val c r + b) S.val,
      setOffset_zero_outside S (c, r) hr _, ?_⟩, ?_⟩
    · have hm := slotWeight_setOffset (c, r) hr (S.val c r + b) S.val
      simp only [S.property.2, Nat.mul_add] at hm
      omega
    · simp [setOffset]
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    funext d s
    by_cases h : (d, s) = (c, r)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hd, hs⟩ := h
      subst d
      subst s
      change setOffset (c, r) (setOffset (c, r) (S.val.val c r - b) S.val.val c r + b)
        (setOffset (c, r) (S.val.val c r - b) S.val.val) c r = _
      simp [setOffset, Nat.sub_add_cancel S.property]
    · change setOffset (c, r) _ (setOffset (c, r) _ S.val.val) d s = _
      simp only [setOffset, h, if_false]
  right_inv S := by
    apply Subtype.ext
    funext d s
    by_cases h : (d, s) = (c, r)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hd, hs⟩ := h
      subst d
      subst s
      change setOffset (c, r) (setOffset (c, r) (S.val c r + b) S.val c r - b)
        (setOffset (c, r) (S.val c r + b) S.val) c r = _
      simp [setOffset]
    · change setOffset (c, r) _ (setOffset (c, r) _ S.val) d s = _
      simp only [setOffset, h, if_false]

theorem cornerSlotsRequiredOffset_unchanged {i δ r b : ℕ} (c : CornerColour)
    (hr : r ∈ interiorOffsets i) (hbr : r * b ≤ δ)
    (S : {S : CornerSlots i δ // b ≤ S.val c r})
    {d : CornerColour} {s : ℕ} (h : (d, s) ≠ (c, r)) :
    (cornerSlotsRequiredOffsetEquiv c hr hbr S).val d s = S.val.val d s := by
  change setOffset (c, r) (S.val.val c r - b) S.val.val d s = _
  simp only [setOffset, h, if_false]

/-- Window exclusions are carried unchanged across the shift when
the terminal colour and offset are allowed. -/
theorem cornerSlotsRequiredOffset_avoids_iff {i δ r b : ℕ} (c : CornerColour)
    (hr : r ∈ interiorOffsets i) (hbr : r * b ≤ δ)
    (S : {S : CornerSlots i δ // b ≤ S.val c r})
    (F : Set (CornerColour × ℕ)) (hF : (c, r) ∉ F) :
    (∀ d s, (d, s) ∈ F → (cornerSlotsRequiredOffsetEquiv c hr hbr S).val d s = 0) ↔
      (∀ d s, (d, s) ∈ F → S.val.val d s = 0) := by
  have hsame (d : CornerColour) (s : ℕ) (hs : (d, s) ∈ F) :=
    cornerSlotsRequiredOffset_unchanged c hr hbr S (show (d, s) ≠ (c, r) from
      fun h => hF (h ▸ hs))
  exact ⟨fun hs d s hf => (hsame d s hf).symm.trans (hs d s hf),
    fun hs d s hf => (hsame d s hf).trans (hs d s hf)⟩

end QMSG.Heisenberg
