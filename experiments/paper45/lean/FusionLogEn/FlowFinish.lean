import FusionLogEn.Layout
import FusionLogEn.AllRAt
import FusionLogEn.RadiusArith

/-! # Flow finishing (Lemma 3.1) and rank-one glue

* Rank-one finish: a single packet at port 0 rotates to site `e` in `e.val ≤ n-1`
  letters, with no further fusion records.
* Lemma 3.1 (combinatorial): `FIN ≤ s(n−1) + (s−1)(n−s)`.
* Glue: Prop. 2.3 stage costs + rank-one finish `≤ n−1` ⇒ total `≤ R(n)`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-- Single packet `P` at port 0, all other ports empty. -/
def RankOneAtZero (s : Placement n (Finset (ZMod n))) (P : Finset (ZMod n)) : Prop :=
  s 0 = some P ∧ ∀ q : ZMod n, q ≠ 0 → s q = none

theorem RankOneAtZero.as_endpoint (s : Placement n (Finset (ZMod n)))
    (P : Finset (ZMod n)) (h : RankOneAtZero s P) :
    s = fun q => if q = 0 then some P else none := by
  obtain ⟨h0, hrest⟩ := h
  funext q
  by_cases hq : q = 0
  · subst hq; simp [h0]
  · simp [hq, hrest q hq]

theorem rotate_rankOneAtZero (P : Finset (ZMod n)) (e : ZMod n) :
    rotate e (fun q : ZMod n => if q = 0 then some P else none) =
      fun q => if q = e then some P else none := by
  funext q
  simp only [rotate]
  by_cases hq : q - e = 0
  · have : q = e := sub_eq_zero.mp hq
    simp [this]
  · have hne : q ≠ e := fun h => hq (h ▸ sub_self e)
    simp [hq, hne]

/-- Rank-one finish (Lemma 3.1 at `s = 1`). -/
theorem rankOne_finish_spec (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (P : Finset (ZMod n)) (e : ZMod n) (h : RankOneAtZero s.placed P) :
    completeFusionLog F s (pWord e.val) = [] ∧
      (run F s (pWord e.val)).placed =
        (fun q => if q = e then some P else none) ∧
      (pWord e.val).length ≤ n - 1 := by
  have hlog : completeFusionLog F s (pWord e.val) = [] := by
    simpa [pWord_eq_replicate] using completeFusionLog_pWord F s e.val
  refine ⟨hlog, ?_, ?_⟩
  · rw [run_rotation F s e, RankOneAtZero.as_endpoint s.placed P h, rotate_rankOneAtZero]
  · rw [pWord_length]
    exact Nat.le_pred_of_lt (ZMod.val_lt e)

theorem rankOne_finish_to_endpointAt (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (e : ZMod n) (h : RankOneAtZero s.placed Finset.univ) :
    completeFusionLog F s (pWord e.val) = [] ∧
      (run F s (pWord e.val)).placed = endpointAt e ∧
      (pWord e.val).length ≤ n - 1 := by
  have ⟨hlog, hpl, hlen⟩ := rankOne_finish_spec F s Finset.univ e h
  refine ⟨hlog, ?_, hlen⟩
  rw [hpl]
  funext q; simp [endpointAt]

/-- Lemma 3.1 (combinatorial form). -/
theorem flow_finish_cost_le (n s legs pulls : ℕ) (_hs : 1 ≤ s)
    (hlegs : legs ≤ s * (n - 1))
    (hpulls : pulls ≤ (s - 1) * (n - s)) :
    legs + pulls ≤ s * (n - 1) + (s - 1) * (n - s) := by
  omega

/-- Special case `s = 1`. -/
theorem flow_finish_rank_one_le (n finish : ℕ) (h : finish ≤ n - 1) :
    finish ≤ 1 * (n - 1) + (1 - 1) * (n - 1) := by
  omega

/-- Theorem A arithmetic at rank one. -/
theorem theorem_A_rank_one_arithmetic (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (legs ks : ℕ → ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - 1 → legs i ≤ n)
    (hk : ∀ i < n - 1, ks i ≤ i + 1)
    (finish : ℕ) (hfin : finish ≤ n - 1) :
    (∑ i ∈ range (n - 1), (legs i + ks i)) + finish ≤
      (3 * n - 4) * (n + 1) / 2 :=
  greedy_rank_one_cost_le_R n hn legs ks h0 hl hk finish hfin

/-- Carrier-continuation leg equals `n` when `V` sits at port `k` (U at 0). -/
theorem carrier_continuation_leg_eq_n {k : ℕ} (hk0 : 2 ≤ k) (hkn : k < n) :
    rotToPort1 (k : ZMod n) + k - 1 = n := by
  have hval : ((1 : ZMod n) - (k : ZMod n)).val = n - k + 1 := by
    have : (1 : ZMod n) - (k : ZMod n) = (((n - k) + 1 : ℕ) : ZMod n) := by
      have h : ((n - k + 1 : ℕ) : ZMod n) = (↑(n - k) : ZMod n) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [h, Nat.cast_sub (by omega : k ≤ n), ZMod.natCast_self]
      ring
    have hlt : n - k + 1 < n := by omega
    rw [this, ZMod.val_natCast_of_lt hlt]
  simp only [rotToPort1]
  omega

/-- First-stage rotation for `{a}|{a+1}` equals `(-a).val`. -/
theorem first_stage_rot_eq (a : ZMod n) :
    rotToPort1 (a + 1) = (-a).val := by
  simp only [rotToPort1]
  congr 1
  ring

/-- After any successful `rideWord`/`stageWordFrom` fusion, the merge sits at port 0
with port 1 empty — the `RankOneAtZero` shape when it is the last fusion. -/
theorem stageWordFrom_leaves_merge_at_zero (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (u : ZMod n) (k : ℕ)
    (h : AdjacentPorts s.placed U V u k) :
    (run F s (stageWordFrom (u + (k : ZMod n)) k)).placed 0 = some (U ∪ V) ∧
      (run F s (stageWordFrom (u + (k : ZMod n)) k)).placed 1 = none := by
  exact (stageWord_spec_of_adjacentPorts hn F s U V u k h).2

end FusionLogEn
