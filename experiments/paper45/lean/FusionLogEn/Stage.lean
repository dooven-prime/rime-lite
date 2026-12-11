import FusionLogEn.CarrierChain

/-! # Stage word for riding a right parent onto a left parent at ports 0,1

The paper's greedy stage (notes §2), once the cursor sits at the first atom of
`U` with `V` already at the first hole after `U`, is exactly
`rideWord k = [.d] ++ pdWord (k-1)` with `k = |U|`. Its length is `2k-1 = k+(k-1)`.

This file records that length identity and the one-step fusion when the parents
already occupy ports `0,1`. The general hole-riding execution (`RideInv` /
`rideWord_spec`) lives in `GreedyStage.lean`. The all-rank layout and
flow-finishing construction are assembled in `JointRadiusCompression.lean`.

Also: every carrier-chain distance is ≤ R(n), with equality at X* (`a = 1`, `e = n-1`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Ride the packet at port 1 across `k-1` holes onto the packet at port 0, then fuse.
For `k = 1` this is just `[d]`. -/
def rideWord (k : ℕ) : List Letter :=
  match k with
  | 0 => []
  | k' + 1 => [.d] ++ pdWord k'

theorem rideWord_length (k : ℕ) (hk : 1 ≤ k) :
    (rideWord k).length = 2 * k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [rideWord, List.length_append, List.length_singleton, pdWord_length]
  omega

theorem rideWord_length_as_leg_plus_k (k : ℕ) (hk : 1 ≤ k) :
    (rideWord k).length = k + (k - 1) := by
  rw [rideWord_length k hk]; omega

/-- One-step fusion: parents already at ports 0 and 1. -/
theorem rideWord_one_fuses (hn : 2 ≤ n) (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (U V : Finset (ZMod n))
    (h0 : s.placed 0 = some U) (h1 : s.placed 1 = some V) :
    completeFusionLog F s (rideWord 1) = [⟨U, V, U ∪ V⟩] ∧
      (run F s (rideWord 1)).placed 0 = some (U ∪ V) ∧
      (run F s (rideWord 1)).placed 1 = none := by
  simp only [rideWord, pdWord, List.append_nil]
  constructor
  · simp [completeFusionLog, h0, h1]
  constructor
  · change (stepDefect F s).placed 0 = some (U ∪ V)
    rw [stepDefect_placed]
    simp [fusionPlacement, h0, h1]
  · simpa [run, step] using defect_port_one_empty F s hn

theorem neg_one_val (hn : 2 ≤ n) : (-(1 : ZMod n)).val = n - 1 := by
  have h : ((n - 1 : ℕ) : ZMod n) = -(1 : ZMod n) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self]
    ring
  rw [← h, ZMod.val_natCast_of_lt (by omega)]

/-- `body.length + 2(n-1) = R(n)`. -/
theorem allRBody_two_tails_eq_R (hn : 3 ≤ n) :
    (allRBody n).length + 2 * (n - 1) = (3 * n - 4) * (n + 1) / 2 := by
  have hs : (allRBody n).length + (n - 1) = (allRCanonicalWord n).length := by
    rw [allRCanonicalWord_eq_body_tail, List.length_append, pWord_length]
  have hLR : (allRCanonicalWord n).length = (3 * n * (n - 1)) / 2 - 1 :=
    allRCanonicalWord_length hn
  have hR : (3 * n * (n - 1)) / 2 - 1 + (n - 1) = (3 * n - 4) * (n + 1) / 2 :=
    farLength_closed hn
  calc
    (allRBody n).length + 2 * (n - 1)
        = (allRBody n).length + (n - 1) + (n - 1) := by omega
    _ = (allRCanonicalWord n).length + (n - 1) := by rw [hs]
    _ = (3 * n * (n - 1)) / 2 - 1 + (n - 1) := by rw [hLR]
    _ = (3 * n - 4) * (n + 1) / 2 := hR

theorem carrier_chain_X_star_cost (hn : 3 ≤ n) :
    (-(1 : ZMod n)).val + (allRBody n).length + ((n - 1 : ℕ) : ZMod n).val =
      (3 * n - 4) * (n + 1) / 2 := by
  rw [neg_one_val (by omega), ZMod.val_natCast_of_lt (by omega)]
  have := allRBody_two_tails_eq_R hn
  omega

theorem carrier_chain_cost_le_R (hn : 3 ≤ n) (a e : ZMod n) :
    (-a).val + (allRBody n).length + e.val ≤ (3 * n - 4) * (n + 1) / 2 := by
  have h1 : (-a).val ≤ n - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
  have h2 : e.val ≤ n - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
  have hR := allRBody_two_tails_eq_R hn
  omega

end FusionLogEn
