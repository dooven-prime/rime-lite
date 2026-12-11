import FusionLogEn.FlowFinishGeom

/-! # Glue fragments toward unconditional `d ≤ M(s)` / `D ≤ R`

* `covering_forest_layout_with_rot_le_twoR`: covering forest + rot finish ≤ R.
* `seed_run_rank_s_forested`: attainable seed words stay `IntervalForested`.
* `finish_of_openRideSpecs_le_budget`: corridor specs give fusion-free FIN ≤ Lemma 3.1.
* `covering_forest_with_finish_le_twoR`: layout + any budgeted finish ≤ R.

Full unconditional ∀ attainable rank-s still needs: extract covering packets from
an arbitrary `IntervalForested` endpoint and build gap-flow `OpenRideSpecsValid`
to that target.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

theorem covering_forest_layout_with_rot_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (packets : List (IntervalPacket n)) (s : ℕ) (e : ZMod n)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length + e.val) ≤
      twoR n :=
  (covering_forest_layout_with_rot_le_twoM_auto n hn packets s e hs hsn
    hlen hsum hdisj).trans (twoM_le_twoR n s hs hsn)

theorem covering_forest_with_finish_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets)
    (σ : FlowFinishSchedule n) (hbud : FlowFinishBudget n s σ) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length +
      σ.word.length) ≤ twoR n :=
  (covering_forest_with_finish_le_twoM n hn packets s hs hsn hlen hsum hdisj σ
    hbud).trans (twoM_le_twoR n s hs hsn)

/-- Every seed word remains interval-forested (packet trees at occupied ports). -/
theorem seed_run_rank_forested (hn : 2 ≤ n) (F : Finset (ZMod n)) (w : List Letter) :
    IntervalForested (run F (singletonExecution n) w).placed :=
  seed_run_intervalForested hn F w

/-- Occupied-port count of a forested placement. -/
theorem IntervalForested.rank_eq_supp_card {s : Placement n (Finset (ZMod n))}
    (_h : IntervalForested s) :
    RankS s (supp s).card :=
  (RankS_iff_supp_card s (supp s).card).mpr rfl

/-- Corridor-spec finish is fusion-free and meets Lemma 3.1 length. -/
theorem finish_of_openRideSpecs_length_le (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s₀ : Execution n (ZMod n)) (sRank : ℕ)
    (hs : 1 ≤ sRank) (hsn : sRank ≤ n)
    (specs : List (OpenRideSpec n)) (finalRot : ℕ)
    (hvalid : OpenRideSpecsValid F s₀ specs)
    (hcard : specs.length ≤ sRank - 1)
    (hlegs : ∀ σ ∈ specs, OpenRideSpec.LegOk (n := n) σ)
    (hpull : ∀ σ ∈ specs, σ.f ≤ n - sRank)
    (hfin : finalRot ≤ n - 1) :
    let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
    completeFusionLog F s₀ σ.word = [] ∧
      σ.word.length ≤ sRank * (n - 1) + (sRank - 1) * (n - sRank) := by
  intro σ
  obtain ⟨_, hbud, hfree⟩ :=
    finish_of_openRideSpecs hn F s₀ sRank hs hsn specs finalRot
      hvalid hcard hlegs hpull hfin
  exact ⟨hfree, flowFinishSchedule_length_le_budget sRank σ hbud⟩

/-- Conditional all-objects fragment: covering forest layout + budgeted finish ⇒ ≤ M(s).
This is the arithmetic/layout half of Theorem A for interval forests. -/
theorem theorem_A_covering_forest_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets)
    (σ : FlowFinishSchedule n) (hbud : FlowFinishBudget n s σ) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length +
      σ.word.length) ≤ twoM n s :=
  covering_forest_with_finish_le_twoM n hn packets s hs hsn hlen hsum hdisj σ hbud

/-- Same with corridor-spec finish constructed from geometry. -/
theorem theorem_A_covering_forest_with_specs_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets)
    (s₀ : Execution n (ZMod n))
    (specs : List (OpenRideSpec n)) (finalRot : ℕ)
    (_hvalid : OpenRideSpecsValid F s₀ specs)
    (hcard : specs.length ≤ s - 1)
    (hlegs : ∀ σ ∈ specs, OpenRideSpec.LegOk (n := n) σ)
    (hpull : ∀ σ ∈ specs, σ.f ≤ n - s)
    (hfin : finalRot ≤ n - 1) :
    let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length +
      σ.word.length) ≤ twoM n s := by
  intro σ
  have hbud := finishSchedule_of_specs_budget n s hs (by omega) specs finalRot
    hcard hlegs hpull hfin
  exact theorem_A_covering_forest_le_twoM n hn packets s hs hsn hlen hsum hdisj σ hbud

end FusionLogEn
