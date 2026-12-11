import FusionLogEn.LiftedPullAccounting

/-! # Modular lower bound for cursor travel

If the cursor residue advances by one around the circle, while a `p` letter
moves it backward by one, then at least `n - 1` positive rotations are needed.
This is the arithmetic component of the proposed last-pull argument; relating
the cursor residue at actual event times is a separate execution lemma.
-/

namespace FusionLogEn

/-- A cursor advance of one residue requires at least `n - 1` positive
rotations. -/
theorem nat_sub_ge_modulus_pred_of_neg_cursor_step
    (n earlier later : ℕ) [NeZero n] (hle : earlier ≤ later)
    (hcursor : -(later : ZMod n) = -(earlier : ZMod n) + 1) :
    n - 1 ≤ later - earlier := by
  have hmod : (later : ZMod n) - (earlier : ZMod n) = -1 := by
    have hnext : (later : ZMod n) = (earlier : ZMod n) - 1 := by
      calc
        (later : ZMod n) = - (-(later : ZMod n)) := by ring
        _ = - (-(earlier : ZMod n) + 1) := congrArg Neg.neg hcursor
        _ = (earlier : ZMod n) - 1 := by ring
    rw [hnext]
    ring
  have hcast : ((later - earlier : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub hle]
    exact hmod
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_neg_one] at hval
  have hmodle : (later - earlier) % m.succ ≤ later - earlier :=
    Nat.mod_le _ _
  omega

end FusionLogEn
