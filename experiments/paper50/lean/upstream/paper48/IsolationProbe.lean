import ActualSummary

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogCompression FusionLogReplay

variable {n : ℕ} [NeZero n]

def dpWord : ℕ → Word
  | 0 => []
  | k + 1 => [.d, .p] ++ dpWord k

def isolateWord (q : ZMod n) : Word :=
  pWord (2 - q).val ++ dpWord (n - 2)

theorem dpWord_length (k : ℕ) : (dpWord k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [dpWord, ih]
      omega

omit [NeZero n] in
theorem rotationWordMap (k : ℕ) (z : ZMod n) :
    wordMap (pWord k) z = z + (k : ZMod n) := by
  induction k with
  | zero => simp [pWord, wordMap, forwardMapRun]
  | succ k ih =>
      rw [pWord, wordMap_append, Function.comp_apply, ih]
      change (z + (k : ZMod n)) + 1 = z + ((k + 1 : ℕ) : ZMod n)
      push_cast
      exact add_assoc _ _ _

omit [NeZero n] in
theorem one_dpWordMap (z : ZMod n) :
    wordMap [.d, .p] z = if z = 1 then 1 else z + 1 := by
  change collapsePosition z + 1 = _
  by_cases h : z = 1 <;> simp [collapsePosition, h]

omit [NeZero n] in
/-- Distance to the absorbing site 1 counts down once per block. -/
theorem dpWordMap_distance (r k : ℕ) (hr : r < n) :
    wordMap (dpWord k) (1 - (r : ZMod n)) = 1 - ((r - k : ℕ) : ZMod n) := by
  induction k generalizing r with
  | zero => simp [dpWord, wordMap, forwardMapRun]
  | succ k ih =>
      rw [dpWord, wordMap_append, Function.comp_apply, one_dpWordMap]
      cases r with
      | zero => simpa using ih 0 hr
      | succ r =>
          have hc : ((r + 1 : ℕ) : ZMod n) ≠ 0 := by
            intro h
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt hr, ZMod.val_zero] at hv
            omega
          have hne : (1 : ZMod n) - ((r + 1 : ℕ) : ZMod n) ≠ 1 :=
            fun h => hc (sub_eq_self.mp h)
          rw [if_neg hne]
          have hstep : (1 : ZMod n) - ((r + 1 : ℕ) : ZMod n) + 1 =
              1 - (r : ZMod n) := by
            push_cast
            ring
          rw [hstep, ih r (by omega), Nat.succ_sub_succ_eq_sub]

theorem isolateWordMap (q z : ZMod n) (hn : 3 ≤ n) :
    wordMap (isolateWord q) z = if z = q then 0 else 1 := by
  unfold isolateWord
  rw [wordMap_append, Function.comp_apply, rotationWordMap, ZMod.natCast_zmod_val]
  let t := z + (2 - q)
  let r := ((1 : ZMod n) - t).val
  have hr : r < n := ZMod.val_lt _
  have hrt : (r : ZMod n) = 1 - t := ZMod.natCast_zmod_val _
  have ht : t = 1 - (r : ZMod n) := by rw [hrt]; ring
  have hmaxCast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one]
    ring
  have hmax : r = n - 1 ↔ z = q := by
    constructor
    · intro h
      rw [h, hmaxCast] at hrt
      change -(1 : ZMod n) = 1 - (z + (2 - q)) at hrt
      linear_combination hrt
    · intro h
      have hcast : (r : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [hrt, hmaxCast]
        dsimp [t]
        rw [h]
        ring
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt (by omega : n - 1 < n)] at hval
      exact hval
  change wordMap (dpWord (n - 2)) t = _
  rw [ht, dpWordMap_distance r (n - 2) hr]
  by_cases hz : z = q
  · rw [if_pos hz, hmax.mpr hz, show n - 1 - (n - 2) = 1 by omega]
    simp
  · have hle : r ≤ n - 2 := by have := mt hmax.mp hz; omega
    simp [hz, Nat.sub_eq_zero_of_le hle]

theorem isolateWord_d_length (q : ZMod n) (hn : 3 ≤ n) :
    (isolateWord q ++ [Letter.d]).length ≤ 3 * n - 4 := by
  have hr : (2 - q).val < n := ZMod.val_lt _
  simp [isolateWord, dpWord_length, pWord_length]
  omega

end HistoryContextAlgebra
