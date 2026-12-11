import FusionLogEn.GapFlowInduction

/-! # fin_words glue: aligned extract + normalized residual flows ⇒ `≤ M(s)` / `≤ R`

`GapRideStepsValid` is now *produced*, not assumed:
`gapRideStepsValid_finRides` (unconditional Ready restore along the whole scheme schedule).
Remaining hypotheses here: the extract (`IntervalForested`, `Covers`, an aligned
`ForestPorts` realized at `s₀`), the flow balance against target gaps, and `LegOk`
for each generated ride.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-- Total flow accessor for a normalized flow vector. -/
def NormalizedFlows.flowD {s : ℕ} (φ : NormalizedFlows n s) (j : ℕ) : ℕ := φ.flows[j]?.getD 0

theorem NormalizedFlows.flowD_le {s : ℕ} (φ : NormalizedFlows n s) (j : ℕ) :
    φ.flowD j ≤ n - s := by
  unfold NormalizedFlows.flowD
  rcases h : φ.flows[j]? with _ | f
  · simp
  · simpa using φ.hcap f (List.mem_of_getElem? h)

theorem NormalizedFlows.exists_zero_base {s : ℕ} (φ : NormalizedFlows n s) :
    ∃ b < s, φ.flowD (b % s) = 0 := by
  obtain ⟨i, hi, h0⟩ := φ.hzero
  exact ⟨i, hi, by simpa [NormalizedFlows.flowD, Nat.mod_eq_of_lt hi] using h0⟩

/-- **fin_words Theorem A (rank s)**: aligned extract + normalized flows with residual
balance ⇒ valid gap-ride steps whose total word fits `M(s)` and `R`, given `LegOk`. -/
theorem theorem_A_rank_s_finWords (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) (origin : ZMod n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs2 : 2 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts s₀.placed origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (φ : NormalizedFlows n sRank) (gStar : ℕ → ℕ) (b : ℕ)
    (hb : φ.flowD (b % sRank) = 0)
    (hbal : ∀ m, m + 2 ≤ sRank →
      gStar ((b + m + 1) % sRank) + φ.flowD ((b + m + 1) % sRank) =
        (FlowForest.ofAligned fp origin hpos).gapD ((b + m + 1) % sRank) +
          φ.flowD ((b + m) % sRank))
    (finalRot : ℕ) (hfin : finalRot ≤ n - 1) :
    ∃ steps : List (GapRideStep n),
      GapRideStepsValid F s₀ steps ∧ steps.length ≤ sRank - 1 ∧
      (∀ σ ∈ steps, σ.f ≤ n - sRank) ∧
      ((∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk (n := n) σ) →
        let specs := steps.map GapRideStep.toSpec
        let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
        2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
          σ.word.length) ≤ twoM n sRank ∧
        2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
          σ.word.length) ≤ twoR n) := by
  set ff := FlowForest.ofAligned fp origin hpos
  have hRf := realizes_flowForest_of_aligned s₀.placed origin fp hR hA hpos hkle
  have hD := FlowForest.ofAligned_portsDistinct fp origin hpos hA
  have hM := ofAligned_gapsMatchPorts fp origin hpos hA
  have hfn : ∀ j, φ.flowD j < n := fun j => by
    have := φ.flowD_le j; omega
  obtain ⟨steps, hv, hlen, hmem⟩ :=
    gapRideStepsValid_finRides (by omega) hs2 F s₀ ff hRf hD hM b φ.flowD gStar hb hfn hbal
  have hpull : ∀ σ ∈ steps, σ.f ≤ n - sRank := fun σ hσ => by
    obtain ⟨j, _, hj⟩ := hmem σ hσ; rw [hj]; exact φ.flowD_le j
  refine ⟨steps, hv, hlen, hpull, fun hlegs => ?_⟩
  have hcard : (steps.map GapRideStep.toSpec).length ≤ sRank - 1 := by simpa using hlen
  have hpull' : ∀ σ ∈ steps.map GapRideStep.toSpec, σ.f ≤ n - sRank := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    exact hpull τ hτ
  have hM' := covering_forested_with_gapSteps_le_twoM n hn F s₀ h hc sRank hrank (by omega) hsn
    steps finalRot hv hcard hlegs hpull' hfin
  exact ⟨hM', hM'.trans (twoM_le_twoR n sRank (by omega) hsn)⟩

/-- If the finishing source keeps site zero occupied, every generated ride is
`LegOk`; the conditional word-cost conclusion above then becomes unconditional.
The covering-forest layout source satisfies this anchor by `LayoutChain`. -/
theorem theorem_A_rank_s_finWords_with_zero_anchor (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) (origin : ZMod n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) (hc : Covers s)
    (sRank : ℕ) (hrank : (supp s).card = sRank)
    (hs2 : 2 ≤ sRank) (hsn : sRank + 1 ≤ n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts s₀.placed origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (φ : NormalizedFlows n sRank) (gStar : ℕ → ℕ) (b : ℕ)
    (hb : φ.flowD (b % sRank) = 0)
    (hbal : ∀ m, m + 2 ≤ sRank →
      gStar ((b + m + 1) % sRank) + φ.flowD ((b + m + 1) % sRank) =
        (FlowForest.ofAligned fp origin hpos).gapD ((b + m + 1) % sRank) +
          φ.flowD ((b + m) % sRank))
    (finalRot : ℕ) (hfin : finalRot ≤ n - 1)
    (hzero : s₀.placed 0 ≠ none) :
    ∃ steps : List (GapRideStep n),
      GapRideStepsValid F s₀ steps ∧ steps.length ≤ sRank - 1 ∧
      (∀ σ ∈ steps, σ.f ≤ n - sRank) ∧
      (∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk σ) ∧
      (let specs := steps.map GapRideStep.toSpec
       let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
       2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
         σ.word.length) ≤ twoM n sRank ∧
       2 * ((layoutChainWord (0 : ZMod n) (forestMerges h.packetList)).length +
         σ.word.length) ≤ twoR n) := by
  obtain ⟨steps, hv, hlen, hpull, hconditional⟩ :=
    theorem_A_rank_s_finWords hn F s₀ origin h hc sRank hrank hs2 hsn fp hR hA
      hpos hkle φ gStar b hb hbal finalRot hfin
  have hlegs : ∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk σ :=
    hv.legs_of_zero_occupied (by omega) hzero
  exact ⟨steps, hv, hlen, hpull, hlegs, hconditional hlegs⟩

end FusionLogEn
