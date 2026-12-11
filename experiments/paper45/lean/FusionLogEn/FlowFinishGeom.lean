import FusionLogEn.ForestLayout

/-! # Finish geometry: general corridors, multi-ride chains, auto first-leg

* `openSlide_corridor`: OpenSlideInv from an explicit empty corridor of length `f`.
* `OpenRideSpec` / `openRideChain_of_specs` / `finishSchedule_of_specs_budget`:
  build `OpenRideChain` + `FlowFinishBudget` from corridor ride specs.
* `flow_pulls_le_budget`: Σ f ≤ (s−1)(n−s) from per-ride capacity `f ≤ n−s`.
* `forestMerges_first_digon` / `covering_forest_first_leg_auto`: drop `hfirst`.
* `covering_forest_layout_with_rot_le_twoM_auto`: zero-flow ≤ M(s), no first-leg hyp.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-! ## General open corridor -/

theorem openSlide_corridor (s : Placement n (Finset (ZMod n))) (B : Finset (ZMod n))
    (f : ℕ) (_hn : 2 ≤ n) (hf0 : 0 < f) (hfn : f < n)
    (h1 : s 1 = some B)
    (hempty : ∀ i : ℕ, i < f → s (1 - (f : ZMod n) + (i : ZMod n)) = none) :
    OpenSlideInv s B f := by
  refine ⟨hf0, hfn, h1, ?_, ?_⟩
  · simpa using hempty 0 hf0
  · intro i hi hik
    exact hempty i hik

theorem openSlide_corridor_after_pWord (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (rot f : ℕ)
    (hf0 : 0 < f) (hfn : f < n)
    (h1 : (run F s (pWord rot)).placed 1 = some B)
    (hempty : ∀ i : ℕ, i < f →
      (run F s (pWord rot)).placed (1 - (f : ZMod n) + (i : ZMod n)) = none) :
    OpenSlideInv (run F s (pWord rot)).placed B f :=
  openSlide_corridor _ B f hn hf0 hfn h1 hempty

/-! ## Multi-ride specs → OpenRideChain + budget -/

structure OpenRideSpec (n : ℕ) [NeZero n] where
  rot : ℕ
  f : ℕ
  hf0 : 1 ≤ f
  hfn : f < n
  B : Finset (ZMod n)

def OpenRideSpec.toRide (σ : OpenRideSpec n) : FlowRide n :=
  ⟨σ.rot, σ.f, σ.hf0⟩

def OpenRideSpec.pCount (σ : OpenRideSpec n) : ℕ := σ.rot + (σ.f - 1)

def OpenRideSpec.LegOk (σ : OpenRideSpec n) : Prop := σ.pCount ≤ n - 1

theorem OpenRideSpec.toRide_pCount (σ : OpenRideSpec n) :
    σ.toRide.pCount = σ.pCount := rfl

theorem OpenRideSpec.toRide_dCount (σ : OpenRideSpec n) :
    σ.toRide.dCount = σ.f := rfl

theorem OpenRideSpec.toRide_LegOk (σ : OpenRideSpec n) (h : σ.LegOk) :
    FlowRide.LegOk (n := n) σ.toRide := by
  simpa [FlowRide.LegOk, OpenRideSpec.LegOk, OpenRideSpec.toRide_pCount,
    OpenRideSpec.pCount, OpenRideSpec.toRide, FlowRide.pCount] using h

/-- Sequential corridor hypotheses for a list of specs. -/
def OpenRideSpecsValid (F : Finset (ZMod n)) :
    Execution n (ZMod n) → List (OpenRideSpec n) → Prop
  | _, [] => True
  | s, σ :: rest =>
      (run F s (pWord σ.rot)).placed 1 = some σ.B ∧
        (∀ i : ℕ, i < σ.f →
          (run F s (pWord σ.rot)).placed
            (1 - (σ.f : ZMod n) + (i : ZMod n)) = none) ∧
        OpenRideSpecsValid F (run F s σ.toRide.word) rest

theorem openRideChain_of_specs (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ (s : Execution n (ZMod n)) (specs : List (OpenRideSpec n)),
      OpenRideSpecsValid F s specs →
      OpenRideChain F s (specs.map OpenRideSpec.toRide)
  | _, [], _ => trivial
  | s, σ :: rest, ⟨h1, hempty, hrest⟩ => by
      have hf0' : 0 < σ.f := Nat.lt_of_lt_of_le (Nat.succ_pos 0) σ.hf0
      have hopen := openSlide_corridor_after_pWord hn F s σ.B σ.rot σ.f
        hf0' σ.hfn h1 hempty
      refine ⟨⟨σ.B, by simpa [OpenRideSpec.toRide] using hopen⟩, ?_⟩
      simpa [List.map_cons, OpenRideSpec.toRide] using
        openRideChain_of_specs hn F (run F s σ.toRide.word) rest hrest

private theorem list_sum_le_card_mul (fs : List ℕ) (b : ℕ)
    (h : ∀ x ∈ fs, x ≤ b) :
    fs.sum ≤ fs.length * b := by
  induction fs with
  | nil => simp
  | cons x rest ih =>
      have hx : x ≤ b := h x (List.Mem.head _)
      have hr : rest.sum ≤ rest.length * b :=
        ih (fun y hy => h y (List.Mem.tail _ hy))
      simp only [List.sum_cons, List.length_cons]
      calc
        x + rest.sum ≤ b + rest.length * b := Nat.add_le_add hx hr
        _ = (rest.length + 1) * b := by ring

/-- Pull capacity: each `f ≤ n−s` and ≤ `s−1` rides ⇒ Lemma 3.1 pull budget. -/
theorem flow_pulls_le_budget (n s : ℕ) (fs : List ℕ)
    (hcard : fs.length ≤ s - 1)
    (hbound : ∀ f ∈ fs, f ≤ n - s) :
    fs.sum ≤ (s - 1) * (n - s) := by
  have h1 := list_sum_le_card_mul fs (n - s) hbound
  exact le_trans h1 (Nat.mul_le_mul_right _ hcard)

theorem specs_dCount_sum (specs : List (OpenRideSpec n)) :
    ((specs.map OpenRideSpec.toRide).map FlowRide.dCount).sum =
      (specs.map (fun σ => σ.f)).sum := by
  induction specs with
  | nil => simp
  | cons σ rest ih =>
      simp only [List.map_cons, List.sum_cons, OpenRideSpec.toRide_dCount]
      exact congrArg (fun t => σ.f + t) ih

theorem finishSchedule_of_specs_budget (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s ≤ n)
    (specs : List (OpenRideSpec n)) (finalRot : ℕ)
    (hcard : specs.length ≤ s - 1)
    (hlegs : ∀ σ ∈ specs, OpenRideSpec.LegOk (n := n) σ)
    (hpull : ∀ σ ∈ specs, σ.f ≤ n - s)
    (hfin : finalRot ≤ n - 1) :
    FlowFinishBudget n s ⟨specs.map OpenRideSpec.toRide, finalRot⟩ := by
  refine multiRide_budget n s hs hsn (specs.map OpenRideSpec.toRide) finalRot ?_ ?_ ?_ hfin
  · simpa using hcard
  · intro r hr
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr
    exact OpenRideSpec.toRide_LegOk σ (hlegs σ hσ)
  · have hsum := specs_dCount_sum specs
    rw [hsum]
    exact flow_pulls_le_budget n s (specs.map (fun σ => σ.f))
      (by simpa using hcard)
      (by
        intro f hf
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hf
        exact hpull σ hσ)

/-- Package: valid corridor specs ⇒ fusion-free finish word + Lemma 3.1 budget. -/
theorem finish_of_openRideSpecs (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s₀ : Execution n (ZMod n)) (sRank : ℕ)
    (hs : 1 ≤ sRank) (hsn : sRank ≤ n)
    (specs : List (OpenRideSpec n)) (finalRot : ℕ)
    (hvalid : OpenRideSpecsValid F s₀ specs)
    (hcard : specs.length ≤ sRank - 1)
    (hlegs : ∀ σ ∈ specs, OpenRideSpec.LegOk (n := n) σ)
    (hpull : ∀ σ ∈ specs, σ.f ≤ n - sRank)
    (hfin : finalRot ≤ n - 1) :
    let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
    OpenRideChain F s₀ σ.rides ∧
      FlowFinishBudget n sRank σ ∧
      completeFusionLog F s₀ σ.word = [] := by
  intro σ
  have hchain := openRideChain_of_specs hn F s₀ specs hvalid
  have hbud := finishSchedule_of_specs_budget n sRank hs hsn specs finalRot
    hcard hlegs hpull hfin
  have hfree := flowFinish_openChain_fusionFree hn F s₀ σ
    (by simpa [σ] using hchain)
  exact ⟨by simpa [σ] using hchain, hbud, hfree⟩

/-! ## Auto first-leg for covering forests -/

theorem forestMerges_first_digon :
    ∀ (packets : List (IntervalPacket n)),
      forestMerges packets ≠ [] →
        ∃ m rest, forestMerges packets = m :: rest ∧ m.kU = 1 ∧ m.kV = 1
  | [], h => by simp [forestMerges] at h
  | p :: rest, h => by
      rw [forestMerges_cons] at h ⊢
      by_cases hp : p.tree.asMerges = []
      · have hrest : forestMerges rest ≠ [] := by
          intro hr; simp [hp, hr] at h
        obtain ⟨m, rest', hm, hk1, hk2⟩ := forestMerges_first_digon rest hrest
        refine ⟨m, rest', ?_, hk1, hk2⟩
        simp [hp, hm]
      · obtain ⟨m, rest', hm, hk1, hk2⟩ := p.tree.first_merge_is_digon hp
        refine ⟨m, rest' ++ forestMerges rest, ?_, hk1, hk2⟩
        simp [hm]

theorem covering_forest_first_leg_auto (packets : List (IntervalPacket n))
    (hne : forestMerges packets ≠ []) :
    rotToPort1 (layoutChainVs (0 : ZMod n) (forestMerges packets) 0) +
      layoutChainKs (0 : ZMod n) (forestMerges packets) 0 - 1 ≤ n - 1 := by
  obtain ⟨m, rest, hm, hk1, _hk2⟩ := forestMerges_first_digon packets hne
  have hvs : layoutChainVs (0 : ZMod n) (forestMerges packets) 0 = m.target 0 := by
    simp [hm, layoutChainVs]
  have hks : layoutChainKs (0 : ZMod n) (forestMerges packets) 0 = m.kU := by
    simp [hm, layoutChainKs]
  rw [hvs, hks, hk1]
  have : rotToPort1 (m.target 0) + 1 - 1 = rotToPort1 (m.target 0) := by omega
  rw [this]
  exact Nat.le_sub_one_of_lt (rotToPort1_lt (m.target 0))

/-- Same as `covering_forest_layout_with_rot_le_twoM` but first-leg is proved. -/
theorem covering_forest_layout_with_rot_le_twoM_auto (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (packets : List (IntervalPacket n)) (s : ℕ) (e : ZMod n)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length + e.val) ≤
      twoM n s := by
  have hlenMs : (forestMerges packets).length = n - s :=
    covering_forest_merges_length packets s hlen hsum
  have hne : forestMerges packets ≠ [] := by
    intro heq
    have : n - s = 0 := by simpa [heq] using hlenMs.symm
    omega
  exact covering_forest_layout_with_rot_le_twoM n hn packets s e hs hsn hlen hsum hdisj
    (covering_forest_first_leg_auto packets hne)

/-- Staged covering-forest layout + arbitrary Lemma 3.1 finish schedule ≤ M(s). -/
theorem covering_forest_with_finish_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets)
    (σ : FlowFinishSchedule n) (hbud : FlowFinishBudget n s σ) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length +
      σ.word.length) ≤ twoM n s := by
  have hn2 : 2 ≤ n := by omega
  set ms := forestMerges packets
  obtain ⟨hchain, hlenMs, hk⟩ :=
    covering_forest_layoutChain hn2 (allRSelectedPair n) packets s hlen hsum hdisj
  have hne : ms ≠ [] := by
    intro heq
    have : n - s = 0 := by simpa [ms, heq] using hlenMs.symm
    omega
  have hfirst := covering_forest_first_leg_auto packets (by simpa [ms] using hne)
  let legs' := fun i : ℕ =>
    rotToPort1 (layoutChainVs (0 : ZMod n) ms i) +
      layoutChainKs (0 : ZMod n) ms i - 1
  let ks' := fun i : ℕ => layoutChainKs (0 : ZMod n) ms i
  have hlenStage : ∀ i < n - s,
      (stageWordFrom (layoutChainVs (0 : ZMod n) ms i)
        (layoutChainKs (0 : ZMod n) ms i)).length = legs' i + ks' i := by
    intro i hi
    have hki : 0 < ks' i :=
      (layoutChainKs_spec 0 ms i (by rwa [show ms.length = n - s from hlenMs])).1
    exact stageWordFrom_length_leg_k _ hki
  have h0leg : legs' 0 ≤ n - 1 := by simpa [legs', ms] using hfirst
  have hl : ∀ i, 1 ≤ i → i < n - s → legs' i ≤ n := by
    intro i hi hi'
    have hL : LegOk (layoutChainVs (0 : ZMod n) ms i)
        (layoutChainKs (0 : ZMod n) ms i) :=
      layoutChain_legOk hn2 (allRSelectedPair n) hchain i hi (by rwa [hlenMs])
    exact hL.2.2
  have hk' : ∀ i < n - s, ks' i ≤ i + 1 := fun i hi => hk i hi
  have hwordSum :
      (layoutChainWord (0 : ZMod n) ms).length =
        ∑ i ∈ range (n - s), (legs' i + ks' i) := by
    have h1 := layoutChainWord_length_eq_sum (0 : ZMod n) ms
    rw [show ms.length = n - s from hlenMs] at h1
    refine Eq.trans h1 ?_
    apply Finset.sum_congr rfl
    intro i hi
    exact hlenStage i (Finset.mem_range.mp hi)
  have harith :=
    staged_with_flow_finish_le_twoM n s hs hsn legs' ks' σ h0leg hl hk' hbud
  rw [hwordSum]
  exact harith

end FusionLogEn
