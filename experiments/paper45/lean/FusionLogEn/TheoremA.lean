import FusionLogEn.FlowFinish
import FusionLogEn.RankOneBound
import FusionLogEn.ParseIntervalLog
import FusionLogEn.GreedyStage

/-! # Theorem A: per-rank cost `≤ M(s)` (arithmetic + flow-finish fragments)

Costs are tracked in doubled form (`twoR`, `twoM`) to stay exact in `ℕ`.
`M n s` / `R n` are the halved displays; main inequalities are stated doubled.

* `theorem_A_arithmetic_doubled`: Prop. 2.3 for `j = n−s` + Lemma 3.1 finish
  ⇒ `2 · total ≤ twoM n s` (i.e. total ≤ `M(s)`).
* `twoM_le_twoR`, `twoM_eq_twoR_rank_one`, `twoM_add_four_le_twoR`.
* Rank `s = n`: seed rotations cost `≤ n−1`.
* `slide_one_spec`: fusion-free one-hole pull (Lemma 3.1 atomic step).

Unconditional “every attainable rank-`s` object has `d ≤ M(s)`” still needs
Lemma 2.1 layout existence for arbitrary logs and a full multi-ride finish schedule.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-- Joint radius `R(n) = (3n−4)(n+1)/2` (display form). -/
def R (n : ℕ) : ℕ := (3 * n - 4) * (n + 1) / 2

/-- Per-rank bound `M(s) = R − s(s+1)/2 + 1` (display form). -/
def M (n s : ℕ) : ℕ := R n + 1 - s * (s + 1) / 2

theorem R_eq_twoR_div (n : ℕ) : R n = twoR n / 2 := by
  simp only [R, twoR]

theorem twoM_eq_twoR_rank_one (n : ℕ) : twoM n 1 = twoR n :=
  twoM_one n

theorem twoM_le_twoR (n s : ℕ) (hs : 1 ≤ s) (_hsn : s + 1 ≤ n) :
    twoM n s ≤ twoR n := by
  unfold twoM
  have : 2 ≤ s * (s + 1) := by nlinarith
  omega

theorem twoM_add_four_le_twoR (n s : ℕ) (hs : 2 ≤ s) (hsn : s + 1 ≤ n) :
    twoM n s + 4 ≤ twoR n :=
  twoM_lt n s hs hsn

private theorem greedy_plus_finish_max_eq_twoM (n s : ℕ)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n) :
    2 * ((n - 1) + n * ((n - s) - 1)) + (n - s) * ((n - s) + 1)
      + 2 * (s * (n - 1) + (s - 1) * (n - s)) = twoM n s := by
  have hid := total_identity n s hs hsn
  unfold twoM
  omega

/-- **Theorem A arithmetic (doubled):** greedy `j = n−s` + Lemma 3.1 finish
gives `2 · total ≤ twoM n s`, i.e. total ≤ `M(s)`. -/
theorem theorem_A_arithmetic_doubled (n s : ℕ) (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (legs ks : ℕ → ℕ) (finish : ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hfin : finish ≤ s * (n - 1) + (s - 1) * (n - s)) :
    2 * ((∑ i ∈ range (n - s), (legs i + ks i)) + finish) ≤ twoM n s := by
  have hj : 1 ≤ n - s := by omega
  have hphase := greedy_phase_bound n (n - s) hj legs ks h0 hl hk
  have hphase' :
      2 * (∑ i ∈ range (n - s), (legs i + ks i)) ≤
        2 * ((n - 1) + n * ((n - s) - 1)) + (n - s) * ((n - s) + 1) := by
    simpa using hphase
  have hfin2 : 2 * finish ≤ 2 * (s * (n - 1) + (s - 1) * (n - s)) :=
    Nat.mul_le_mul_left _ hfin
  have hmax := greedy_plus_finish_max_eq_twoM n s hs hsn
  calc
    2 * ((∑ i ∈ range (n - s), (legs i + ks i)) + finish)
        = 2 * (∑ i ∈ range (n - s), (legs i + ks i)) + 2 * finish := by ring
    _ ≤ 2 * ((n - 1) + n * ((n - s) - 1)) + (n - s) * ((n - s) + 1)
          + 2 * (s * (n - 1) + (s - 1) * (n - s)) :=
        Nat.add_le_add hphase' hfin2
    _ = twoM n s := hmax

/-- Same bound implies `2 · total ≤ twoR`, hence total ≤ `R` after halving. -/
theorem theorem_A_arithmetic_le_twoR (n s : ℕ) (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (legs ks : ℕ → ℕ) (finish : ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hfin : finish ≤ s * (n - 1) + (s - 1) * (n - s)) :
    2 * ((∑ i ∈ range (n - s), (legs i + ks i)) + finish) ≤ twoR n := by
  exact (theorem_A_arithmetic_doubled n s hs hsn legs ks finish h0 hl hk hfin).trans
    (twoM_le_twoR n s hs hsn)

/-- Packaging with explicit stage lengths. -/
theorem staged_rank_s_length_le_twoM (n s : ℕ)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (stageLens : ℕ → ℕ) (finish : ℕ)
    (legs ks : ℕ → ℕ)
    (hlen : ∀ i < n - s, stageLens i = legs i + ks i)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hfin : finish ≤ s * (n - 1) + (s - 1) * (n - s)) :
    2 * ((∑ i ∈ range (n - s), stageLens i) + finish) ≤ twoM n s := by
  have hsum :
      ∑ i ∈ range (n - s), stageLens i = ∑ i ∈ range (n - s), (legs i + ks i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hlen i (Finset.mem_range.mp hi)
  rw [hsum]
  exact theorem_A_arithmetic_doubled n s hs hsn legs ks finish h0 hl hk hfin

/-- Rank `s = n`: only rotations from the seed; cost `≤ n−1`. -/
theorem rank_n_distance_le (_hn : 2 ≤ n) (e : ZMod n) :
    ∃ w : List Letter,
      (run (allRSelectedPair n) (singletonExecution n) w).placed =
        rotate e (singletonExecution n).placed ∧
      w.length ≤ n - 1 ∧
      completeFusionLog (allRSelectedPair n) (singletonExecution n) w = [] := by
  refine ⟨pWord e.val, ?_, ?_, ?_⟩
  · have h := run_rotation (allRSelectedPair n) (singletonExecution n) e
    exact congrArg Execution.placed h
  · rw [pWord_length]; exact Nat.le_pred_of_lt (ZMod.val_lt e)
  · simpa [pWord_eq_replicate] using
      completeFusionLog_pWord (allRSelectedPair n) (singletonExecution n) e.val

/-- Fusion-free one-hole slide: empty port 0, packet at port 1. -/
theorem slide_one_spec (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n))
    (h0 : s.placed 0 = none) (h1 : s.placed 1 = some B) :
    completeFusionLog F s [.d] = [] ∧
      (run F s [.d]).placed 0 = some B ∧
      (run F s [.d]).placed 1 = none ∧
      (∀ q : ZMod n, q ≠ 0 → q ≠ 1 →
        (run F s [.d]).placed q = s.placed q) := by
  have hone : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [completeFusionLog, h0]
  · change (stepDefect F s).placed 0 = some B
    rw [stepDefect_placed]
    simp [fusionPlacement, h0, h1]
  · change (stepDefect F s).placed 1 = none
    rw [stepDefect_placed]
    simp [fusionPlacement, hone]
  · intro q hq0 hq1
    change (stepDefect F s).placed q = s.placed q
    rw [stepDefect_placed]
    exact fusionPlacement_preserves_off_ports s.placed q hq0 hq1

/-- Lemma 3.1 combined budget (re-export). -/
theorem lemma_3_1_finish_budget (n s legs pulls : ℕ) (hs : 1 ≤ s)
    (hlegs : legs ≤ s * (n - 1))
    (hpulls : pulls ≤ (s - 1) * (n - s)) :
    legs + pulls ≤ s * (n - 1) + (s - 1) * (n - s) :=
  flow_finish_cost_le n s legs pulls hs hlegs hpulls

/-- Length of a fusion-free ride of `f ≥ 1` hole transfers. -/
theorem flow_ride_length (f : ℕ) (hf : 1 ≤ f) :
    (rideWord f).length = 2 * f - 1 :=
  rideWord_length f hf

/-- Special case: Theorem A arithmetic at rank one recovers `≤ R` (doubled). -/
theorem theorem_A_rank_one_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (legs ks : ℕ → ℕ) (finish : ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - 1 → legs i ≤ n)
    (hk : ∀ i < n - 1, ks i ≤ i + 1)
    (hfin : finish ≤ n - 1) :
    2 * ((∑ i ∈ range (n - 1), (legs i + ks i)) + finish) ≤ twoR n := by
  have h := theorem_A_arithmetic_doubled n 1 (by omega) (by omega) legs ks finish h0
    (by intro i hi hik; exact hl i hi (by omega))
    (by intro i hi; exact hk i (by omega))
    (by
      -- s=1: finish ≤ 1*(n-1)+(1-1)*(n-1) = n-1
      simpa using hfin)
  simpa [twoM_one] using h


/-- Re-export: fusion-free open ride (Lemma 3.1 corridor step). -/
theorem open_slide_rideWord_spec (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (k : ℕ)
    (h : OpenSlideInv s.placed B k) :
    completeFusionLog F s (rideWord k) = [] ∧
      (run F s (rideWord k)).placed 0 = some B ∧
      (run F s (rideWord k)).placed 1 = none :=
  openSlide_rideWord_spec hn F s B k h

end FusionLogEn
