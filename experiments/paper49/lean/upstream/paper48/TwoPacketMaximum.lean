import TwoPacketSeparation

namespace HistoryContextAlgebra

variable {n : ℕ} [NeZero n]

def sharpDepth (n : ℕ) : ℕ := 5 * n / 3 - 2

private theorem ordered_gaps (a b : ZMod n) (h : toPort a < toPort b) :
    gap a b = toPort b - toPort a ∧ gap b a = n - (toPort b - toPort a) := by
  let k := toPort b - toPort a
  have hkb : k ≤ toPort b := Nat.sub_le _ _
  have hb : toPort b < n := ZMod.val_lt _
  have hk : k < n := lt_of_le_of_lt hkb hb
  have hp : 0 < k := Nat.sub_pos_of_lt h
  have hc (z : ZMod n) : (toPort z : ZMod n) = 1 - z := ZMod.natCast_zmod_val _
  have eq : (k : ZMod n) = a - b := by
    dsimp [k]
    rw [Nat.cast_sub h.le, hc, hc]
    abel
  constructor
  · change (a - b).val = k
    rw [← eq, ZMod.val_natCast_of_lt hk]
  · have he : ((n - k : ℕ) : ZMod n) = b - a := by
      rw [Nat.cast_sub hk.le, ZMod.natCast_self, eq]
      abel
    change (b - a).val = n - k
    rw [← he, ZMod.val_natCast_of_lt (by omega : n - k < n)]

private theorem ordered_firstFusionCost (a b : ZMod n) (hlt : toPort a < toPort b) :
    firstFusionCost a b =
      toPort a + min (2 * (toPort b - toPort a)) (2 * n - (toPort b - toPort a)) - 1 := by
  obtain ⟨h₁, h₂⟩ := ordered_gaps a b hlt
  have hb : toPort b < n := ZMod.val_lt _
  rw [firstFusionCost, directedCost, directedCost, h₁, h₂]
  omega

private theorem ordered_firstFusionCost_le (a b : ZMod n) (hlt : toPort a < toPort b) :
    firstFusionCost a b ≤ sharpDepth n := by
  rw [ordered_firstFusionCost a b hlt, sharpDepth]
  have hb : toPort b < n := ZMod.val_lt _
  omega

theorem firstFusionCost_le_sharpDepth (a b : ZMod n) (hne : a ≠ b) :
    firstFusionCost a b ≤ sharpDepth n := by
  have h : toPort a ≠ toPort b := fun h => hne (toPort_injective h)
  rcases lt_or_gt_of_ne h with h | h
  · exact ordered_firstFusionCost_le a b h
  · rw [firstFusionCost_comm]
    exact ordered_firstFusionCost_le b a h

/-- The optimal cyclic gap attains the bound on actual two-site data. -/
theorem exists_sharp_two_packet (hn : 3 ≤ n) :
    ∃ a b : ZMod n, a ≠ b ∧ firstFusionCost a b = sharpDepth n := by
  let h := 2 * n / 3
  let r := n - 1 - h
  let s := n - 1
  have hrs : r < s := by dsimp [r, s, h]; omega
  have hsn : s < n := by dsimp [s]; omega
  let a : ZMod n := 1 - (r : ZMod n)
  let b : ZMod n := 1 - (s : ZMod n)
  have ha : toPort a = r := by
    rw [toPort, show a = 1 - (r : ZMod n) from rfl, sub_sub_cancel,
      ZMod.val_natCast_of_lt (hrs.trans hsn)]
  have hb : toPort b = s := by
    rw [toPort, show b = 1 - (s : ZMod n) from rfl, sub_sub_cancel,
      ZMod.val_natCast_of_lt hsn]
  refine ⟨a, b, fun he => (Nat.ne_of_lt hrs) (ha.symm.trans ((congrArg toPort he).trans hb)), ?_⟩
  rw [ordered_firstFusionCost a b (by rw [ha, hb]; exact hrs), ha, hb, sharpDepth]
  dsimp [r, s, h]
  omega

end HistoryContextAlgebra
