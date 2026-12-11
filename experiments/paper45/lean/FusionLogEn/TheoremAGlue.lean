import FusionLogEn.GapFlow

/-! # Glue: packet extract + covering forest + gap-flow finish → ≤ M(s)

* `IntervalForested.covering_packets` supplies the forest input.
* `covering_forested_with_finish_le_twoM`: extract + any Lemma 3.1 schedule ≤ M(s).
* `covering_forested_with_gapFlow_le_twoM`: extract + `GapFlowPlan` + corridors ≤ M(s).
* `covering_forested_rot_le_twoM`: extract + rotation-only finish ≤ M(s)
  (zero-flow subclass; `OpenRideSpecsValid` discharged).
* `covering_forested_*_le_twoR`: same ≤ R via `twoM_le_twoR`.

Unconditional ∀ attainable rank-s still needs geometric `GapFlowCorridors`
for arbitrary targets (normalized flows beyond rotation-only).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-- Covering forested placement ⇒ layout+finish ≤ M(s). -/
theorem covering_forested_with_finish_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (σ : FlowFinishSchedule n) (hbud : FlowFinishBudget n sRank σ) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      σ.word.length) ≤ twoM n sRank := by
  obtain ⟨hlen, hdisj, hsum⟩ := h.covering_packets hc sRank hrank
  exact covering_forest_with_finish_le_twoM n hn h.packetList sRank hs hsn
    hlen hsum hdisj σ hbud

/-- Same with a gap-flow plan + corridor witnesses. -/
theorem covering_forested_with_gapFlow_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n))
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (π : GapFlowPlan n sRank)
    (_hpack : π.packets = h.packetList)
    (hcor : GapFlowCorridors F s₀ π.specs) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      π.schedule.word.length) ≤ twoM n sRank := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, hbud, _⟩ := finish_of_gapFlowPlan hn2 F s₀ π hs (by omega) hcor
  obtain ⟨hlen, hdisj, hsum⟩ := h.covering_packets hc sRank hrank
  exact covering_forest_with_finish_le_twoM n hn h.packetList sRank hs hsn
    hlen hsum hdisj π.schedule hbud

/-- Rotation-only (zero-flow) finish from extracted packets ≤ M(s). -/
theorem covering_forested_rot_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (e : ZMod n) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      e.val) ≤ twoM n sRank := by
  obtain ⟨hlen, hdisj, hsum⟩ := h.covering_packets hc sRank hrank
  exact covering_forest_layout_with_rot_le_twoM_auto n hn h.packetList sRank e
    hs hsn hlen hsum hdisj

theorem covering_forested_with_finish_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (σ : FlowFinishSchedule n) (hbud : FlowFinishBudget n sRank σ) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      σ.word.length) ≤ twoR n :=
  (covering_forested_with_finish_le_twoM n hn h hc sRank hrank hs hsn σ hbud).trans
    (twoM_le_twoR n sRank hs hsn)

theorem covering_forested_rot_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (e : ZMod n) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      e.val) ≤ twoR n :=
  (covering_forested_rot_le_twoM n hn h hc sRank hrank hs hsn e).trans
    (twoM_le_twoR n sRank hs hsn)

/-- Seed-run covering forested endpoint + budgeted finish ≤ M(s). -/
theorem seed_run_covering_with_finish_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (w : List Letter) (sRank : ℕ)
    (hc : Covers (run F (singletonExecution n) w).placed)
    (hrank : (supp (run F (singletonExecution n) w).placed).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (σ : FlowFinishSchedule n) (hbud : FlowFinishBudget n sRank σ) :
    let h := seed_run_intervalForested (by omega) F w
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      σ.word.length) ≤ twoM n sRank := by
  intro h
  exact covering_forested_with_finish_le_twoM n hn h hc sRank hrank hs hsn σ hbud

/-- Conditional Theorem A: covering forested + gap-flow corridors ⇒ ≤ M(s).
Geometric `GapFlowCorridors` for arbitrary targets remains the open step. -/
theorem theorem_A_covering_forested_with_gapFlow_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n))
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (π : GapFlowPlan n sRank)
    (hpack : π.packets = h.packetList)
    (hcor : GapFlowCorridors F s₀ π.specs) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      π.schedule.word.length) ≤ twoM n sRank :=
  covering_forested_with_gapFlow_le_twoM n hn F s₀ h hc sRank hrank hs hsn π hpack hcor

/-- Same ≤ R. -/
theorem theorem_A_covering_forested_with_gapFlow_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n))
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (π : GapFlowPlan n sRank)
    (hpack : π.packets = h.packetList)
    (hcor : GapFlowCorridors F s₀ π.specs) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      π.schedule.word.length) ≤ twoR n :=
  (theorem_A_covering_forested_with_gapFlow_le_twoM n hn F s₀ h hc sRank hrank
    hs hsn π hpack hcor).trans (twoM_le_twoR n sRank hs hsn)

end FusionLogEn
