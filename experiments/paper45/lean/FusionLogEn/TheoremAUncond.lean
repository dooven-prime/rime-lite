import FusionLogEn.GapFlowGeom

/-! # Toward unconditional ∀ rank-s `d ≤ M(s)` / `D ≤ R`

Geometric corridors:
* zero-flow: `rotOnlyPlan_corridors` / `gapFlowCorridors_nil`
* single nonzero ride from aligned parked covering: `gapFlowCorridors_single`
* multi-ride: `gapFlowCorridors_of_steps` given `GapRideStepsValid`

Glue with extract + covering forest layout:
* `covering_forested_with_gapSteps_le_twoM` / `_le_twoR`
* `theorem_A_rank_s_of_gapSteps_le_twoM` — conditional on `GapRideStepsValid`
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-- Extract + covering forest + gap-ride steps ⇒ ≤ M(s). -/
theorem covering_forested_with_gapSteps_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n))
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (steps : List (GapRideStep n)) (finalRot : ℕ)
    (hsteps : GapRideStepsValid F s₀ steps)
    (hcard : (steps.map GapRideStep.toSpec).length ≤ sRank - 1)
    (hlegs : ∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk (n := n) σ)
    (hpull : ∀ σ ∈ steps.map GapRideStep.toSpec, σ.f ≤ n - sRank)
    (hfin : finalRot ≤ n - 1) :
    let specs := steps.map GapRideStep.toSpec
    let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      σ.word.length) ≤ twoM n sRank := by
  intro specs σ
  have hcor : GapFlowCorridors F s₀ specs :=
    gapFlowCorridors_of_steps (by omega) F s₀ steps hsteps
  have hbud := finishSchedule_of_specs_budget n sRank hs (by omega) specs finalRot
    hcard hlegs hpull hfin
  obtain ⟨hlen, hdisj, hsum⟩ := h.covering_packets hc sRank hrank
  exact covering_forest_with_finish_le_twoM n hn h.packetList sRank hs hsn
    hlen hsum hdisj σ hbud

theorem covering_forested_with_gapSteps_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n))
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (steps : List (GapRideStep n)) (finalRot : ℕ)
    (hsteps : GapRideStepsValid F s₀ steps)
    (hcard : (steps.map GapRideStep.toSpec).length ≤ sRank - 1)
    (hlegs : ∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk (n := n) σ)
    (hpull : ∀ σ ∈ steps.map GapRideStep.toSpec, σ.f ≤ n - sRank)
    (hfin : finalRot ≤ n - 1) :
    let specs := steps.map GapRideStep.toSpec
    let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      σ.word.length) ≤ twoR n := by
  intro specs σ
  exact (covering_forested_with_gapSteps_le_twoM n hn F s₀ h hc sRank hrank hs hsn
    steps finalRot hsteps hcard hlegs hpull hfin).trans
    (twoM_le_twoR n sRank hs hsn)

/-- Single nonzero gap ride + extract ⇒ ≤ M(s). -/
theorem covering_forested_single_gapRide_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) (origin : ZMod n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts s₀.placed origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ fp.gap i hi) (hfinRot : ℕ) (hfin : hfinRot ≤ n - 1)
    (hleg : OpenRideSpec.LegOk (n := n) (gapRideStepAt fp origin i f hi hf0 hfn).toSpec)
    (hpull : f ≤ n - sRank)
    (hs0 : 2 ≤ sRank) :
    let specs := [(gapRideStepAt fp origin i f hi hf0 hfn).toSpec]
    let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, hfinRot⟩
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      σ.word.length) ≤ twoM n sRank := by
  intro specs σ
  have hsteps : GapRideStepsValid F s₀ [gapRideStepAt fp origin i f hi hf0 hfn] := by
    refine ⟨gapRideStepAt_ready s₀.placed origin fp hR hA hpos hkle F s₀ rfl i f hi hf0 hfn hf, trivial⟩
  refine covering_forested_with_gapSteps_le_twoM n hn F s₀ h hc sRank hrank hs hsn
    [gapRideStepAt fp origin i f hi hf0 hfn] hfinRot hsteps ?_ ?_ ?_ hfin
  · simp; omega
  · intro τ hτ
    simp at hτ; subst hτ; exact hleg
  · intro τ hτ
    simp at hτ; subst hτ; exact hpull

/-- Rotation-only (zero-flow) covering forested ⇒ ≤ M(s). -/
theorem covering_forested_rot_le_twoM_uncond (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs : 1 ≤ sRank) (hsn : sRank + 1 ≤ n) (e : ZMod n) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
      e.val) ≤ twoM n sRank :=
  covering_forested_rot_le_twoM n hn h hc sRank hrank hs hsn e

end FusionLogEn
