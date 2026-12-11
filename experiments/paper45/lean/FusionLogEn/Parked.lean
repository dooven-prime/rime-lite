import FusionLogEn.Layout
import FusionLogEn.FlowFinish
import FusionLogEn.StagedRankOne

/-! # Parked invariant; flat (k=1) and carrier-spine layout steps

Layout existence for the inductive class of rank-one words built from the seed
by flat (`k = 1`) and carrier-spine greedy stages. Each step discharges
`AdjacentPorts` + `LegOk`, so length `≤ R(n)` follows from `staged_rank_one_*`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

def Parked (s : Placement n (Finset (ZMod n))) (origin : ZMod n) : Prop :=
  ∀ q B, s q = some B → ∃ k, 0 < k ∧ k ≤ n ∧ B = cyclicInterval (origin + q) k

theorem seed_parked : Parked (n := n) (singletonExecution n).placed 0 := by
  intro q B hq
  refine ⟨1, by omega, ?_, ?_⟩
  · have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega
  · have h := singleton_seed_at (n := n) q
    have : B = {q} := Option.some.inj (hq.symm.trans h)
    simp [this, cyclicInterval_one]

theorem Parked.rotate {s : Placement n (Finset (ZMod n))} {origin : ZMod n}
    (h : Parked s origin) (j : ZMod n) :
    Parked (rotate j s) (origin - j) := by
  intro q B hq
  change s (q - j) = some B at hq
  obtain ⟨k, hk0, hkn, hB⟩ := h (q - j) B hq
  refine ⟨k, hk0, hkn, ?_⟩
  rw [hB]; congr 1; ring

private theorem one_ne_zero_n (hn : 1 < n) : (1 : ZMod n) ≠ 0 := by
  intro h; have := ZMod.one_eq_zero_iff.mp h; omega

theorem fusion_k1_parked (hn : 2 ≤ n) (s : Placement n (Finset (ZMod n)))
    (origin : ZMod n) (kV : ℕ) (hkV : 0 < kV) (hsum : 1 + kV ≤ n)
    (h0 : s 0 = some (cyclicInterval origin 1))
    (h1 : s 1 = some (cyclicInterval (origin + 1) kV))
    (hP : Parked s origin) :
    fusionPlacement s 0 = some (cyclicInterval origin (1 + kV)) ∧
      fusionPlacement s 1 = none ∧
      Parked (fusionPlacement s) origin := by
  have hunion :
      cyclicInterval origin 1 ∪ cyclicInterval (origin + 1) kV =
        cyclicInterval origin (1 + kV) := by
    simpa using cyclicInterval_union origin 1 kV
  have hone : (1 : ZMod n) ≠ 0 := one_ne_zero_n (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [fusionPlacement, h0, h1, hunion]
  · simp [fusionPlacement, hone]
  · intro q B hq
    by_cases hq0 : q = 0
    · subst q
      have hfz : fusionPlacement s 0 = some (cyclicInterval origin (1 + kV)) := by
        simp [fusionPlacement, h0, h1, hunion]
      have hB : B = cyclicInterval origin (1 + kV) :=
        Option.some.inj (hq.symm.trans hfz)
      refine ⟨1 + kV, by omega, hsum, ?_⟩
      simpa [add_zero] using hB
    · by_cases hq1 : q = 1
      · subst q; simp [fusionPlacement, hone] at hq
      · rw [fusionPlacement_preserves_off_ports s q hq0 hq1] at hq
        exact hP q B hq

theorem spine_adjacentPorts (s : Placement n (Finset (ZMod n)))
    (a : ZMod n) (k : ℕ) (V : Finset (ZMod n))
    (hk0 : 0 < k) (hkn : k < n)
    (hU : s 0 = some (cyclicInterval a k))
    (hV : s (k : ZMod n) = some V)
    (hholes : ∀ i : ℕ, 1 ≤ i → i < k → s (i : ZMod n) = none) :
    AdjacentPorts s (cyclicInterval a k) V 0 k := by
  refine ⟨hk0, hkn, hU, ?_, ?_⟩
  · simpa using hV
  · intro i hi hik; simpa using hholes i hi hik

theorem flat_LegOk (v : ZMod n) (_hn : 2 ≤ n) : LegOk v 1 := by
  refine ⟨by omega, by omega, ?_⟩
  have := rotToPort1_lt v; omega

theorem spine_LegOk {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    LegOk (k : ZMod n) k :=
  carrier_LegOk hk hkn

theorem seed_adjacent_intervals (a : ZMod n) (hn : 2 ≤ n) :
    AdjacentPorts (singletonExecution n).placed
      (cyclicInterval a 1) (cyclicInterval (a + 1) 1) a 1 := by
  simpa [cyclicInterval_one] using singleton_seed_adjacent a hn


/-- First stage from seed fuses `{a}|{a+1}` and leaves the digon at port 0.
Parked at origin `a` is proved by rotate-then-defect. -/
theorem first_stage_parked (hn : 2 ≤ n) (F : Finset (ZMod n)) (a : ZMod n) :
    completeFusionLog F (singletonExecution n) (stageWordFrom (a + 1) 1) =
        [⟨cyclicInterval a 1, cyclicInterval (a + 1) 1, cyclicInterval a 2⟩] ∧
      Parked (run F (singletonExecution n) (stageWordFrom (a + 1) 1)).placed a ∧
      (run F (singletonExecution n) (stageWordFrom (a + 1) 1)).placed 0 =
        some (cyclicInterval a 2) := by
  have hAdj := seed_adjacent_intervals a hn
  have ⟨hlog0, _, _⟩ :=
    stageWord_spec_of_adjacentPorts hn F (singletonExecution n)
      (cyclicInterval a 1) (cyclicInterval (a + 1) 1) a 1 hAdj
  have hunion :
      cyclicInterval a 1 ∪ cyclicInterval (a + 1) 1 = cyclicInterval a 2 := by
    simpa using cyclicInterval_union a 1 1
  have hlog : completeFusionLog F (singletonExecution n) (stageWordFrom (a + 1) 1) =
      [⟨cyclicInterval a 1, cyclicInterval (a + 1) 1, cyclicInterval a 2⟩] := by
    simpa [hunion] using hlog0
  -- rotate by j = 1 - (a+1) = -a, then d
  have hw : stageWordFrom (a + 1) 1 = pWord (rotToPort1 (a + 1)) ++ [.d] := by
    simp [stageWordFrom, stageWord, rideWord, pdWord]
  have hj : (1 : ZMod n) - (a + 1) = -a := by ring
  have hrun_placed :
      (run F (singletonExecution n) (stageWordFrom (a + 1) 1)).placed =
        fusionPlacement (rotate (-a) (singletonExecution n).placed) := by
    rw [hw, run_append]
    have hr := run_rotation F (singletonExecution n) (-a)
    have : rotToPort1 (a + 1) = (-a).val := by
      simp only [rotToPort1, hj]
    rw [this, hr]
    simp [run, step, stepDefect_placed]
  have hrotP : Parked (rotate (-a) (singletonExecution n).placed) a := by
    have h := (seed_parked (n := n)).rotate (-a)
    have : (0 : ZMod n) - (-a) = a := by ring
    rwa [this] at h
  have hrInv := hAdj.rideInv_after_rotate
  have hAt0 : rotate (-a) (singletonExecution n).placed 0 =
      some (cyclicInterval a 1) := by
    convert hrInv.left_at_zero
    ring
  have hAt1 : rotate (-a) (singletonExecution n).placed 1 =
      some (cyclicInterval (a + 1) 1) := by
    convert hrInv.at_one
    ring
  have hfus := fusion_k1_parked hn (rotate (-a) (singletonExecution n).placed) a 1
    (by omega) (by omega) hAt0 hAt1 hrotP
  refine ⟨hlog, ?_, ?_⟩
  · rw [hrun_placed]; exact hfus.2.2
  · rw [hrun_placed]; exact hfus.1

/-- Spine step certificate: left interval at port 0, singleton at port `k`. -/
theorem spine_singleton_adjacent (s : Placement n (Finset (ZMod n)))
    (a : ZMod n) (k : ℕ) (hk0 : 1 ≤ k) (hkn : k < n)
    (hU : s 0 = some (cyclicInterval a k))
    (hV : s (k : ZMod n) = some (cyclicInterval (a + (k : ZMod n)) 1))
    (hholes : ∀ i : ℕ, 1 ≤ i → i < k → s (i : ZMod n) = none) :
    AdjacentPorts s (cyclicInterval a k) (cyclicInterval (a + (k : ZMod n)) 1) 0 k :=
  spine_adjacentPorts s a k _ (by omega) hkn hU hV hholes

def carrierSpineTarget (a : ZMod n) (i : ℕ) : ZMod n :=
  if i = 0 then a + 1 else ((i + 1 : ℕ) : ZMod n)

def carrierSpineK (i : ℕ) : ℕ := i + 1

theorem carrier_spine_legs_ok (n : ℕ) [NeZero n] (hn : 3 ≤ n) (a : ZMod n) :
    rotToPort1 (carrierSpineTarget a 0) + carrierSpineK 0 - 1 ≤ n - 1 ∧
      (1 ≤ carrierSpineK 0) ∧ (carrierSpineK 0 < n) ∧
      (∀ i, 1 ≤ i → i < n - 1 →
        LegOk (carrierSpineTarget a i) (carrierSpineK i)) ∧
      (∀ i < n - 1, carrierSpineK i ≤ i + 1) := by
  have hks0 : 1 ≤ carrierSpineK 0 := by simp [carrierSpineK]
  have hks0n : carrierSpineK 0 < n := by simp [carrierSpineK]; omega
  have hfirst : rotToPort1 (carrierSpineTarget a 0) + carrierSpineK 0 - 1 ≤ n - 1 := by
    simp only [carrierSpineTarget, carrierSpineK, if_true]
    have := first_stage_leg_le a
    omega
  have hleg : ∀ i, 1 ≤ i → i < n - 1 →
      LegOk (carrierSpineTarget a i) (carrierSpineK i) := by
    intro i hi hi'
    simp only [carrierSpineTarget, carrierSpineK, show i ≠ 0 by omega]
    exact spine_LegOk (by omega) (by omega)
  have hk : ∀ i < n - 1, carrierSpineK i ≤ i + 1 := by
    intro i hi; simp [carrierSpineK]
  exact ⟨hfirst, hks0, hks0n, hleg, hk⟩

/-- Unconditional `≤ R` for the carrier-spine stage schedule (any first atom `a`,
any endpoint `e`). Semantic realization of this schedule is the carrier-chain
word (already exact in `CarrierChain`); here the new layout API recharges the
same length bound via `AdjacentPorts`/`LegOk`. -/
theorem carrier_spine_staged_length_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (a e : ZMod n) :
    (∑ i ∈ Finset.range (n - 1),
        (stageWordFrom (carrierSpineTarget a i) (carrierSpineK i)).length) +
      e.val ≤ (3 * n - 4) * (n + 1) / 2 := by
  have h := carrier_spine_legs_ok n hn a
  exact staged_rank_one_with_endpoint_le_R n hn
    (carrierSpineTarget a) carrierSpineK e
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Flat stages always satisfy `LegOk`. Combined with a first-stage leg `≤ n-1`
and `kᵢ = 1 ≤ i+1`, any length-`(n-1)` sequence of flat stages plus finish
has cost `≤ R`. (Layout existence for successive flat merges among parked
intervals is `first_stage_parked` + `fusion_k1_parked` / `stageWord_spec_of_adjacentPorts`.) -/
theorem all_flat_stages_length_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (vs : ℕ → ZMod n) (e : ZMod n)
    (hfirst : rotToPort1 (vs 0) ≤ n - 1) :
    (∑ i ∈ Finset.range (n - 1), (stageWordFrom (vs i) 1).length) + e.val ≤
      (3 * n - 4) * (n + 1) / 2 := by
  have hks0 : 1 ≤ (1 : ℕ) := by omega
  have hks0n : (1 : ℕ) < n := by omega
  have hleg : ∀ i, 1 ≤ i → i < n - 1 → LegOk (vs i) 1 := fun i _ _ => flat_LegOk (vs i) (by omega)
  have hk : ∀ i < n - 1, (1 : ℕ) ≤ i + 1 := fun i hi => by omega
  have hfirst' : rotToPort1 (vs 0) + 1 - 1 ≤ n - 1 := by omega
  simpa using staged_rank_one_with_endpoint_le_R n hn vs (fun _ => 1) e
    hfirst' hks0 hks0n hleg hk


/-- `LegOk` is free whenever the left parent has size at most 2: `rotToPort1 v < n`
gives `rotToPort1 v + k - 1 ≤ n`. -/
theorem left_le_two_LegOk (v : ZMod n) {k : ℕ} (_hn : 2 ≤ n)
    (hk0 : 1 ≤ k) (hk : k ≤ 2) (hkn : k < n) : LegOk v k := by
  refine ⟨hk0, hkn, ?_⟩
  have := rotToPort1_lt v
  omega

/-- Schedules whose left lengths are everywhere `≤ 2` (flat or digon-left) satisfy
Prop. 2.3 legs automatically, so staged length `≤ R`. Combined with
`stage_preserves_strongParked`, every such interval-fusion tree admits an inductive
`StrongParked`/`AdjacentPorts` layout. -/
theorem left_le_two_stages_length_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (vs : ℕ → ZMod n) (ks : ℕ → ℕ) (e : ZMod n)
    (hfirst : rotToPort1 (vs 0) + ks 0 - 1 ≤ n - 1)
    (hks0 : 1 ≤ ks 0) (hks0n : ks 0 < n)
    (hks : ∀ i, 1 ≤ i → i < n - 1 → 1 ≤ ks i ∧ ks i ≤ 2 ∧ ks i < n)
    (hk : ∀ i < n - 1, ks i ≤ i + 1) :
    (∑ i ∈ Finset.range (n - 1), (stageWordFrom (vs i) (ks i)).length) + e.val ≤
      (3 * n - 4) * (n + 1) / 2 := by
  have hleg : ∀ i, 1 ≤ i → i < n - 1 → LegOk (vs i) (ks i) := by
    intro i hi hi'
    have ⟨hk0, hle, hkn⟩ := hks i hi hi'
    exact left_le_two_LegOk (vs i) (by omega) hk0 hle hkn
  exact staged_rank_one_with_endpoint_le_R n hn vs ks e hfirst hks0 hks0n hleg hk

end FusionLogEn
