import FusionLogEn.GapFlowGeom
import FusionLogEn.TheoremAUncond

/-! # Multi-ride gap-flow induction (scheme.py `fin_words`)

After each open ride, restore `RealizesFlowForest` on updated ports/gaps
(`FlowForest.afterRide`) so the next residual ride is corridor-ready.
`GapRideStepsValid` then follows by induction; glue yields ≤ M(s) / ≤ R.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]
variable {sRank : ℕ}

/-! ## EmptyBehind mono -/

theorem EmptyBehind.mono {s : Placement n (Finset (ZMod n))} {v : ZMod n}
    {G f : ℕ} (h : EmptyBehind s v G) (hf : f ≤ G) :
    EmptyBehind s v f := by
  intro i hi
  have hcast : (G : ZMod n) - (f : ZMod n) = ↑(G - f) := by rw [Nat.cast_sub hf]
  have hport : v - (f : ZMod n) + (i : ZMod n) =
      v - (G : ZMod n) + ((G - f + i : ℕ) : ZMod n) := by
    calc
      v - ↑f + ↑i = v - ↑G + (↑G - ↑f + ↑i) := by ring
      _ = v - ↑G + (↑(G - f) + ↑i) := by rw [hcast]
      _ = v - ↑G + ↑(G - f + i) := by rw [← Nat.cast_add]
  rw [hport]
  exact h (G - f + i) (by omega)

/-! ## List sum / set -/

theorem list_sum_set (l : List ℕ) (i x : ℕ) (hi : i < l.length) :
    (l.set i x).sum + l[i] = l.sum + x := by
  induction l generalizing i with
  | nil => cases hi
  | cons a rest ih =>
      cases i with
      | zero =>
          simp [List.set]
          omega
      | succ j =>
          have hj : j < rest.length := Nat.succ_lt_succ_iff.mp (by simpa using hi)
          have hget : (a :: rest)[j + 1] = rest[j] :=
            List.getElem_cons_succ a rest j (by simpa using hi)
          simp only [List.set_cons_succ, List.sum_cons]
          rw [hget]
          have := ih j hj
          omega

theorem gaps_after_sum (gaps : List ℕ) (i j f : ℕ)
    (hi : i < gaps.length) (hj : j < gaps.length) (hne : i ≠ j)
    (hf : f ≤ gaps[i]) :
    (((gaps.set i (gaps[i] - f)).set j (gaps[j] + f))).sum = gaps.sum := by
  have hj' : j < (gaps.set i (gaps[i] - f)).length := by simpa using hj
  have h1 := list_sum_set gaps i (gaps[i] - f) hi
  have h2 := list_sum_set (gaps.set i (gaps[i] - f)) j (gaps[j] + f) hj'
  have hget : (gaps.set i (gaps[i] - f))[j]'(hj') = gaps[j]'(hj) :=
    List.getElem_set_ne (l := gaps) (i := i) (j := j) hne hj'
  rw [hget] at h2
  omega

theorem edge_ne_succ (hs : 2 ≤ sRank) (i : ℕ) (hi : i < sRank) :
    i ≠ (i + 1) % sRank := by
  intro heq
  by_cases hlt : i + 1 < sRank
  · have : (i + 1) % sRank = i + 1 := Nat.mod_eq_of_lt hlt
    omega
  · have : i + 1 = sRank := by omega
    have : (i + 1) % sRank = 0 := by simp [this]
    omega

/-! ## FlowForest -/

structure FlowForest (n sRank : ℕ) [NeZero n] where
  ports : List (ZMod n)
  sizes : List ℕ
  starts : List (ZMod n)
  gaps : List ℕ
  hlenP : ports.length = sRank
  hlenS : sizes.length = sRank
  hlenT : starts.length = sRank
  hlenG : gaps.length = sRank
  hs : 1 ≤ sRank
  hsumS : sizes.sum = n
  hsumG : gaps.sum = n - sRank

def FlowForest.portAt (ff : FlowForest n sRank) (i : ℕ) (hi : i < sRank) : ZMod n :=
  ff.ports[i]'(by simpa [ff.hlenP] using hi)

def FlowForest.sizeAt (ff : FlowForest n sRank) (i : ℕ) (hi : i < sRank) : ℕ :=
  ff.sizes[i]'(by simpa [ff.hlenS] using hi)

def FlowForest.startAt (ff : FlowForest n sRank) (i : ℕ) (hi : i < sRank) : ZMod n :=
  ff.starts[i]'(by simpa [ff.hlenT] using hi)

def FlowForest.gapAt (ff : FlowForest n sRank) (i : ℕ) (hi : i < sRank) : ℕ :=
  ff.gaps[i]'(by simpa [ff.hlenG] using hi)

theorem FlowForest.succ_lt (ff : FlowForest n sRank) (i : ℕ) (_hi : i < sRank) :
    (i + 1) % sRank < sRank :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 0) ff.hs)))

def RealizesFlowForest (pl : Placement n (Finset (ZMod n)))
    (ff : FlowForest n sRank) : Prop :=
  (∀ i : ℕ, (hi : i < sRank) →
    pl (ff.portAt i hi) =
      some (cyclicInterval (ff.startAt i hi) (ff.sizeAt i hi))) ∧
  (∀ i : ℕ, (hi : i < sRank) →
    EmptyBehind pl (ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)) (ff.gapAt i hi))

theorem RealizesFlowForest.emptyBehind_le {pl : Placement n (Finset (ZMod n))}
    {ff : FlowForest n sRank} (h : RealizesFlowForest pl ff)
    (i : ℕ) (hi : i < sRank) (f : ℕ) (hf : f ≤ ff.gapAt i hi) :
    EmptyBehind pl (ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)) f :=
  (h.2 i hi).mono hf

def gapsAfterRide (gaps : List ℕ) (sRank i f : ℕ)
    (hlen : gaps.length = sRank) (hi : i < sRank)
    (hsucc : (i + 1) % sRank < sRank)
    (hf : f ≤ gaps[i]'(hlen ▸ hi)) : List ℕ :=
  let j := (i + 1) % sRank
  (gaps.set i (gaps[i]'(hlen ▸ hi) - f)).set j (gaps[j]'(hlen ▸ hsucc) + f)

theorem gapsAfterRide_sum (gaps : List ℕ) (sRank i f : ℕ)
    (hlen : gaps.length = sRank) (hi : i < sRank)
    (hsucc : (i + 1) % sRank < sRank) (hne : i ≠ (i + 1) % sRank)
    (hf : f ≤ gaps[i]'(hlen ▸ hi)) :
    (gapsAfterRide gaps sRank i f hlen hi hsucc hf).sum = gaps.sum := by
  simp only [gapsAfterRide]
  have hi' : i < gaps.length := hlen ▸ hi
  have hj' : (i + 1) % sRank < gaps.length := hlen ▸ hsucc
  exact gaps_after_sum gaps i ((i + 1) % sRank) f hi' hj' hne hf

def portsAfterRide (ports : List (ZMod n)) (rideIdx : ℕ) (v : ZMod n) (f : ℕ) :
    List (ZMod n) :=
  ports.mapIdx fun k p => if k = rideIdx then (0 : ZMod n) else p - v + ↑f

theorem portsAfterRide_length (ports : List (ZMod n)) (rideIdx : ℕ) (v : ZMod n) (f : ℕ) :
    (portsAfterRide ports rideIdx v f).length = ports.length := by
  simp [portsAfterRide]

theorem portsAfterRide_get (ports : List (ZMod n)) (rideIdx : ℕ) (v : ZMod n) (f k : ℕ)
    (hk : k < ports.length) :
    (portsAfterRide ports rideIdx v f)[k]'(by simpa [portsAfterRide] using hk) =
      if k = rideIdx then (0 : ZMod n) else ports[k]'(hk) - v + ↑f := by
  simp [portsAfterRide, List.getElem_mapIdx]

private theorem sum_sizes_pred (sizes : List ℕ) (hpos : ∀ k ∈ sizes, 1 ≤ k) :
    (sizes.map (fun k => k - 1)).sum + sizes.length = sizes.sum := by
  induction sizes with
  | nil => simp
  | cons k rest ih =>
      have hk : 1 ≤ k := hpos k (List.Mem.head _)
      have hr := ih (fun x hx => hpos x (List.Mem.tail _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

noncomputable def FlowForest.ofAligned (fp : ForestPorts n sRank) (origin : ZMod n)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k) : FlowForest n sRank where
  ports := fp.ports
  sizes := fp.sizes
  starts := fp.ports.map (fun p => origin + p)
  gaps := fp.sizes.map (fun k => k - 1)
  hlenP := fp.hlenP
  hlenS := fp.hlenS
  hlenT := by simpa [List.length_map] using fp.hlenP
  hlenG := by simpa [List.length_map] using fp.hlenS
  hs := fp.hs
  hsumS := fp.hsum
  hsumG := by
    have hEq := sum_sizes_pred fp.sizes hpos
    have : (fp.sizes.map (fun k => k - 1)).sum + sRank = n := by
      simpa [fp.hlenS, fp.hsum] using hEq
    omega

theorem realizes_flowForest_of_aligned
    (pl : Placement n (Finset (ZMod n))) (origin : ZMod n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts pl origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n) :
    RealizesFlowForest pl (FlowForest.ofAligned fp origin hpos) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    dsimp [FlowForest.portAt, FlowForest.startAt, FlowForest.sizeAt, FlowForest.ofAligned]
    simp [List.getElem_map]
    exact hR.2 i hi
  · intro i hi
    have hg : (FlowForest.ofAligned fp origin hpos).gapAt i hi = fp.gap i hi := by
      dsimp [FlowForest.gapAt, FlowForest.ofAligned, ForestPorts.gap, ForestPorts.sizeAt]
      simp [List.getElem_map]
    have hempty := realizes_emptyBehind_aligned pl origin fp hR hA hpos hkle i hi
      ((FlowForest.ofAligned fp origin hpos).gapAt i hi) (by simp [hg])
    dsimp [FlowForest.portAt, FlowForest.ofAligned] at hempty ⊢
    exact hempty

noncomputable def gapRideStepAtFF (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n) : GapRideStep n :=
  let hsucc := ff.succ_lt i hi
  let v := ff.portAt ((i + 1) % sRank) hsucc
  ⟨rotToPort1 v, f, hf0, hfn,
    cyclicInterval (ff.startAt ((i + 1) % sRank) hsucc)
      (ff.sizeAt ((i + 1) % sRank) hsucc), v, rfl⟩

theorem gapRideStepAtFF_ready
    (pl : Placement n (Finset (ZMod n))) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest pl ff)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (hspl : s.placed = pl)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) :
    (gapRideStepAtFF ff i f hi hf0 hfn).Ready F s := by
  constructor
  · rw [hspl]; dsimp [gapRideStepAtFF]; exact hR.1 _ (ff.succ_lt i hi)
  · rw [hspl]; dsimp [gapRideStepAtFF]; exact hR.emptyBehind_le i hi f hf

theorem gapRideStepsValid_singleFF (_hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) :
    GapRideStepsValid F s [gapRideStepAtFF ff i f hi hf0 hfn] :=
  ⟨gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf, trivial⟩

/-- After-ride FlowForest: update ports/gaps; sizes/starts fixed. -/
noncomputable def FlowForest.afterRide (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi) :
    FlowForest n sRank where
  ports := portsAfterRide ff.ports ((i + 1) % sRank)
    (ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)) f
  sizes := ff.sizes
  starts := ff.starts
  gaps := gapsAfterRide ff.gaps sRank i f ff.hlenG hi (ff.succ_lt i hi) hf
  hlenP := by simpa [portsAfterRide_length] using ff.hlenP
  hlenS := ff.hlenS
  hlenT := ff.hlenT
  hlenG := by
    simp only [gapsAfterRide, List.length_set]
    exact ff.hlenG
  hs := ff.hs
  hsumS := ff.hsumS
  hsumG := by
    have hne := edge_ne_succ hs2 i hi
    have hsum := gapsAfterRide_sum ff.gaps sRank i f ff.hlenG hi (ff.succ_lt i hi) hne hf
    simp [hsum, ff.hsumG]

/-- Explicit cons: Ready head + afterRide restore ⇒ `GapRideStepsValid` cons. -/
theorem gapRideStepsValid_cons_afterRide (_hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi)
    (_hPreserve : RealizesFlowForest
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      (ff.afterRide i f hi hs2 hf))
    (rest : List (GapRideStep n))
    (hrest : GapRideStepsValid F
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word) rest) :
    GapRideStepsValid F s (gapRideStepAtFF ff i f hi hf0 hfn :: rest) :=
  ⟨gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf, hrest⟩

/-- Inductive chain of residual rides with capacity + afterRide preservation. -/
def FlowForestRideChain (hn : 2 ≤ n) (hs2 : 2 ≤ sRank) (F : Finset (ZMod n)) :
    Execution n (ZMod n) → FlowForest n sRank → List (ℕ × ℕ) →
    List (GapRideStep n) → Prop
  | s, ff, [], steps => steps = [] ∧ RealizesFlowForest s.placed ff
  | s, ff, (i, f) :: rest, steps =>
      ∃ (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n) (hf : f ≤ ff.gapAt i hi),
        let σ := gapRideStepAtFF ff i f hi hf0 hfn
        let s₁ := run F s σ.toSpec.toRide.word
        let ff₁ := ff.afterRide i f hi hs2 hf
        RealizesFlowForest s.placed ff ∧
          RealizesFlowForest s₁.placed ff₁ ∧
          ∃ restSteps, steps = σ :: restSteps ∧
            FlowForestRideChain hn hs2 F s₁ ff₁ rest restSteps

theorem gapRideStepsValid_of_chain (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) :
    ∀ (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
      (rides : List (ℕ × ℕ)) (steps : List (GapRideStep n)),
      FlowForestRideChain hn hs2 F s ff rides steps →
      GapRideStepsValid F s steps := by
  intro s ff rides steps h
  induction rides generalizing s ff steps with
  | nil =>
      rcases h with ⟨rfl, _⟩
      trivial
  | cons e rest ih =>
      rcases e with ⟨i, f⟩
      rcases h with ⟨hi, hf0, hfn, hf, hR, hR₁, restSteps, rfl, hrest⟩
      exact gapRideStepsValid_cons_afterRide hn hs2 F s ff hR i f hi hf0 hfn hf hR₁
        restSteps (ih _ _ _ hrest)

/-- Glue: chain ⇒ ≤ twoM. -/
theorem covering_forested_of_gapRideSteps_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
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
      σ.word.length) ≤ twoM n sRank :=
  covering_forested_with_gapSteps_le_twoM n hn F s₀ h hc sRank hrank hs hsn
    steps finalRot hsteps hcard hlegs hpull hfin

theorem covering_forested_of_gapRideSteps_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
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
      σ.word.length) ≤ twoR n :=
  (covering_forested_of_gapRideSteps_le_twoM n hn F s₀ h hc sRank hrank hs hsn
    steps finalRot hsteps hcard hlegs hpull hfin).trans
    (twoM_le_twoR n sRank hs hsn)

/-! ## After-ride restoration -/

/-- Pairwise distinct packet roots. -/
def FlowForest.PortsDistinct (ff : FlowForest n sRank) : Prop :=
  ∀ i j : ℕ, (hi : i < sRank) → (hj : j < sRank) →
    i ≠ j → ff.portAt i hi ≠ ff.portAt j hj

/-- Rotated image of port `p` when `v ↦ 1`. -/
def rotFrame (v p : ZMod n) : ZMod n := p - v + 1

theorem rotFrame_v (v : ZMod n) : rotFrame v v = 1 := by
  simp [rotFrame]

/-- Off-corridor: other roots miss `{1-f,…,1}` after rotating `v` to 1. -/
theorem rotFrame_not_inCorridor
    (pl : Placement n (Finset (ZMod n))) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest pl ff) (hD : ff.PortsDistinct)
    (i f : ℕ) (hi : i < sRank) (_hf0 : 1 ≤ f) (hf : f ≤ ff.gapAt i hi)
    (k : ℕ) (hk : k < sRank) (hne : k ≠ (i + 1) % sRank) :
    ¬ InCorridor f
      (rotFrame (ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)) (ff.portAt k hk)) := by
  intro ⟨t, ht, heq⟩
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  set p := ff.portAt k hk
  have hp : p = v - (f : ZMod n) + (t : ZMod n) := by
    simp only [rotFrame] at heq
    calc
      p = (p - v + 1) + v - 1 := by ring
      _ = (1 - ↑f + ↑t) + v - 1 := by rw [heq]
      _ = v - ↑f + ↑t := by ring
  by_cases htf : t = f
  · subst htf
    have hv : p = v := by simp [hp]
    exact (hD k ((i + 1) % sRank) hk (ff.succ_lt i hi) hne) (by simpa [v, p] using hv)
  · have htlt : t < f := by omega
    have hempty := (hR.emptyBehind_le i hi f hf) t htlt
    have hroot := hR.1 k hk
    rw [← hp, hroot] at hempty
    exact absurd hempty (Option.some_ne_none _)

theorem gapRideStepAtFF_word (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n) :
    (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word =
      pWord (rotToPort1 (ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi))) ++
        rideWord f := by
  dsimp [gapRideStepAtFF, GapRideStep.toSpec, OpenRideSpec.toRide, FlowRide.word]

/-- Packet roots after one open ride: ridden → 0, others `p ↦ p - v + f`. -/
theorem realizes_after_gapRide_ports (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) :
    let σ := gapRideStepAtFF ff i f hi hf0 hfn
    let s₁ := run F s σ.toSpec.toRide.word
    let ff₁ := ff.afterRide i f hi hs2 hf
    ∀ k : ℕ, (hk : k < sRank) →
      s₁.placed (ff₁.portAt k hk) =
        some (cyclicInterval (ff₁.startAt k hk) (ff₁.sizeAt k hk)) := by
  intro σ s₁ ff₁ k hk
  have hready := gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf
  have hopen := GapRideStep.openSlide hn F s σ hready
  have hrun : s₁ = run F (run F s (pWord σ.rot)) (rideWord σ.f) := by
    dsimp [s₁]
    simp only [GapRideStep.toSpec, OpenRideSpec.toRide, FlowRide.word]
    rw [run_append]
  have hfσ : σ.f = f := by dsimp [σ, gapRideStepAtFF]
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  have hrotσ : σ.rot = rotToPort1 v := by
    dsimp [σ, gapRideStepAtFF, v]
  have hB : σ.B = cyclicInterval (ff.startAt ((i + 1) % sRank) (ff.succ_lt i hi))
      (ff.sizeAt ((i + 1) % sRank) (ff.succ_lt i hi)) := by
    dsimp [σ, gapRideStepAtFF]
  have hstart : ff₁.startAt k hk = ff.startAt k hk := rfl
  have hsize : ff₁.sizeAt k hk = ff.sizeAt k hk := rfl
  rw [hstart, hsize]
  by_cases hkride : k = (i + 1) % sRank
  · have hport0 : ff₁.portAt k hk = 0 := by
      dsimp only [ff₁, FlowForest.portAt, FlowForest.afterRide]
      simp [portsAfterRide, List.getElem_mapIdx, hkride]
    rw [hport0, hrun, hfσ]
    have ⟨_, hfin0, _⟩ := openSlide_rideWord_spec hn F (run F s (pWord σ.rot)) σ.B f
      (by simpa [hfσ] using hopen)
    rw [hfin0, hB]
    subst hkride; rfl
  · have hport : ff₁.portAt k hk =
        ff.portAt k hk - v + ↑f := by
      dsimp only [ff₁, FlowForest.portAt, FlowForest.afterRide]
      simp [portsAfterRide, List.getElem_mapIdx, hkride, v, FlowForest.portAt]
    rw [hport, hrun, hfσ]
    have hq : ¬ InCorridor f (rotFrame v (ff.portAt k hk)) :=
      rotFrame_not_inCorridor s.placed ff hR hD i f hi hf0 hf k hk hkride
    have hrot_run : (run F s (pWord σ.rot)).placed = rotate (1 - v) s.placed := by
      have hrot' : σ.rot = (1 - v).val := by simpa [rotToPort1] using hrotσ
      simpa [hrot'] using congrArg Execution.placed (run_rotation F s (1 - v))
    have hrot_at : (run F s (pWord σ.rot)).placed (rotFrame v (ff.portAt k hk)) =
        s.placed (ff.portAt k hk) := by
      rw [hrot_run]
      simp only [rotate, rotFrame]
      have : ff.portAt k hk - v + 1 - (1 - v) = ff.portAt k hk := by ring
      simp [this]
    have hopen' : OpenSlideInv (run F s (pWord σ.rot)).placed σ.B f := by
      simpa [hfσ] using hopen
    have hpres := openSlide_preserves_off hn F (run F s (pWord σ.rot)) σ.B f hopen'
      (rotFrame v (ff.portAt k hk)) hq
    have hidx : rotFrame v (ff.portAt k hk) + ↑(f - 1) =
        ff.portAt k hk - v + ↑f := by
      simp only [rotFrame]
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      push_cast; ring
    rw [← hidx, hpres, hrot_at]
    exact hR.1 k hk




/-! ## PortsDistinct from Aligned -/

theorem list_sum_eq_sum_range (l : List ℕ) :
    (range l.length).sum (fun i => l.getD i 0) = l.sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.length_cons, List.sum_cons, sum_range_succ']
      have h0 : (a :: rest).getD 0 0 = a := by simp [List.getD]
      have hrest : ∀ k, (a :: rest).getD (k + 1) 0 = rest.getD k 0 := by
        intro k; simp [List.getD]
      simp only [h0, hrest, ih]
      omega

variable {n : ℕ} [NeZero n] {sRank : ℕ}

theorem sizes_sum_range (fp : ForestPorts n sRank) :
    (range sRank).sum (fun i => fp.sizes.getD i 0) = n := by
  have h := list_sum_eq_sum_range fp.sizes
  simpa [fp.hlenS, fp.hsum] using h

def arcSum (fp : ForestPorts n sRank) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, d' + 1 =>
      if h : i + d' < sRank then arcSum fp i d' + fp.sizeAt (i + d') h
      else arcSum fp i d'

theorem arcSum_succ (fp : ForestPorts n sRank) (i d : ℕ) (h : i + d < sRank) :
    arcSum fp i (d + 1) = arcSum fp i d + fp.sizeAt (i + d) h := by
  simp [arcSum, h]

theorem arcSum_eq_range_sum (fp : ForestPorts n sRank) (i d : ℕ)
    (hbound : i + d ≤ sRank) :
    arcSum fp i d = (range d).sum (fun t => fp.sizes.getD (i + t) 0) := by
  induction d with
  | zero => simp [arcSum]
  | succ d ih =>
      have hd : i + d < sRank := by omega
      rw [arcSum_succ fp i d hd, ih (by omega), sum_range_succ]
      have hlen : i + d < fp.sizes.length := by simpa [fp.hlenS] using hd
      simp [ForestPorts.sizeAt, hlen]

theorem arcSum_pos (fp : ForestPorts n sRank) (hpos : ∀ k ∈ fp.sizes, 1 ≤ k) :
    ∀ i d : ℕ, 0 < d → i + d ≤ sRank → 0 < arcSum fp i d := by
  intro i d hd hbound
  induction d with
  | zero => cases hd
  | succ d ih =>
      have h2 : i + d < sRank := by omega
      rw [arcSum_succ fp i d h2]
      have hsz : 1 ≤ fp.sizeAt (i + d) h2 := fp.sizePos hpos (i + d) h2
      omega

theorem aligned_walk (fp : ForestPorts n sRank) (hA : fp.Aligned)
    (i d : ℕ) (hd : i + d < sRank) :
    fp.portAt (i + d) (by omega) =
      fp.portAt i (by omega) + (arcSum fp i d : ZMod n) := by
  induction d with
  | zero => simp [arcSum]
  | succ d ih =>
      have hd' : i + d < sRank := by omega
      have hA' := hA (i + d) hd'
      have hmod : (i + d + 1) % sRank = i + d + 1 := Nat.mod_eq_of_lt (by omega)
      have hstep : fp.portAt (i + d + 1) (by omega) =
          fp.portAt (i + d) hd' + (fp.sizeAt (i + d) hd' : ZMod n) := by
        simpa [hmod] using hA'
      have heq : i + (d + 1) = i + d + 1 := by omega
      rw [show fp.portAt (i + (d + 1)) (by omega) = fp.portAt (i + d + 1) (by omega) by
        simp [heq]]
      rw [hstep, ih hd', arcSum_succ fp i d hd']
      push_cast; ring

theorem ForestPorts.Aligned.portsDistinct (fp : ForestPorts n sRank)
    (hA : fp.Aligned) (hpos : ∀ k ∈ fp.sizes, 1 ≤ k) :
    ∀ i j : ℕ, (hi : i < sRank) → (hj : j < sRank) →
      i ≠ j → fp.portAt i hi ≠ fp.portAt j hj := by
  intro i j hi hj hne heq
  wlog hlt : i < j generalizing i j hi hj hne heq
  · cases lt_or_eq_of_le (le_of_not_gt hlt) with
    | inl hji => exact this j i hj hi (Ne.symm hne) heq.symm hji
    | inr eq => exact hne eq.symm
  have hw := aligned_walk fp hA i (j - i) (by omega)
  have hjid : i + (j - i) = j := by omega
  simp only [hjid] at hw
  have hsumZ : (arcSum fp i (j - i) : ZMod n) = 0 := by
    apply_fun (fun x : ZMod n => x - fp.portAt i hi) at hw
    rw [heq, sub_self] at hw
    simpa using hw.symm
  have hpos' := arcSum_pos fp hpos i (j - i) (by omega) (by omega)
  have hltn : arcSum fp i (j - i) < n := by
    have htot := sizes_sum_range fp
    have hjlen : j < fp.sizes.length := by simpa [fp.hlenS] using hj
    have hsj : 1 ≤ fp.sizes.getD j 0 := by
      rw [List.getD_eq_getElem _ _ hjlen]
      exact hpos _ (List.getElem_mem hjlen)
    have hle : arcSum fp i (j - i) + fp.sizes.getD j 0 ≤
        (range sRank).sum (fun t => fp.sizes.getD t 0) := by
      rw [arcSum_eq_range_sum fp i (j - i) (by omega)]
      set A : Finset ℕ := (range (j - i)).image (fun t => i + t)
      have hjnotin : j ∉ A := by
        intro h
        rcases mem_image.mp h with ⟨t, ht, heq'⟩
        have : t < j - i := mem_range.mp ht
        omega
      have hinj : ∀ a ∈ range (j - i), ∀ b ∈ range (j - i),
          i + a = i + b → a = b := fun _ _ _ _ h => Nat.add_left_cancel h
      have hsumA :
          A.sum (fun t => fp.sizes.getD t 0) =
            (range (j - i)).sum (fun t => fp.sizes.getD (i + t) 0) := by
        dsimp only [A]
        exact sum_image (f := fun t : ℕ => fp.sizes.getD t 0) hinj
      have hsub : insert j A ⊆ range sRank := by
        intro x hx
        simp only [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_range.mpr hj
        · rcases mem_image.mp (show x ∈ (range (j - i)).image (fun t => i + t) from hx) with ⟨t, ht, rfl⟩
          exact mem_range.mpr (by have : t < j - i := mem_range.mp ht; omega)
      have hinsert := sum_le_sum_of_subset_of_nonneg (s := insert j A) (t := range sRank)
        (f := fun t => fp.sizes.getD t 0) hsub (fun _ _ _ => Nat.zero_le _)
      calc
        (range (j - i)).sum (fun t => fp.sizes.getD (i + t) 0) + fp.sizes.getD j 0
            = A.sum (fun t => fp.sizes.getD t 0) + fp.sizes.getD j 0 := by rw [hsumA]
        _ = fp.sizes.getD j 0 + A.sum (fun t => fp.sizes.getD t 0) := by omega
        _ = (insert j A).sum (fun t => fp.sizes.getD t 0) := by
              simp [sum_insert hjnotin]
        _ ≤ (range sRank).sum (fun t => fp.sizes.getD t 0) := hinsert
    omega
  have hdiv := (ZMod.natCast_eq_zero_iff (arcSum fp i (j - i)) n).mp hsumZ
  exact Nat.not_dvd_of_pos_of_lt hpos' hltn hdiv



theorem FlowForest.ofAligned_portsDistinct
    (fp : ForestPorts n sRank) (origin : ZMod n)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k) (hA : fp.Aligned) :
    (FlowForest.ofAligned fp origin hpos).PortsDistinct := by
  intro i j hi hj hne
  have h := ForestPorts.Aligned.portsDistinct fp hA hpos i j hi hj hne
  simpa [FlowForest.portAt, FlowForest.ofAligned, ForestPorts.portAt] using h


/-! ## EmptyBehind restore -/

theorem empty_preserved_off_corridor (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (σ : GapRideStep n)
    (hready : σ.Ready F s) (e : ZMod n)
    (hempty : s.placed e = none)
    (hoff : ¬ InCorridor σ.f (rotFrame σ.v e)) :
    (run F s σ.toSpec.toRide.word).placed (e - σ.v + ↑σ.f) = none := by
  have hopen := GapRideStep.openSlide hn F s σ hready
  have hrun : run F s σ.toSpec.toRide.word =
      run F (run F s (pWord σ.rot)) (rideWord σ.f) := by
    simp only [GapRideStep.toSpec, OpenRideSpec.toRide, FlowRide.word]
    rw [run_append]
  rw [hrun]
  have hrot_run : (run F s (pWord σ.rot)).placed = rotate (1 - σ.v) s.placed := by
    have hrot' : σ.rot = (1 - σ.v).val := by simpa [rotToPort1] using σ.hrot
    simpa [hrot'] using congrArg Execution.placed (run_rotation F s (1 - σ.v))
  have hrot_at : (run F s (pWord σ.rot)).placed (rotFrame σ.v e) = s.placed e := by
    rw [hrot_run]; simp only [rotate, rotFrame]
    have : e - σ.v + 1 - (1 - σ.v) = e := by ring
    simp [this]
  have hpres := openSlide_preserves_off hn F (run F s (pWord σ.rot)) σ.B σ.f hopen
    (rotFrame σ.v e) hoff
  have hidx : rotFrame σ.v e + ↑(σ.f - 1) = e - σ.v + ↑σ.f := by
    simp only [rotFrame]
    obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.succ_pos 0) σ.hf0))
    simp [hf']
    ring
  rw [← hidx, hpres, hrot_at, hempty]

theorem afterRide_gap_ride (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi) :
    (ff.afterRide i f hi hs2 hf).gapAt i hi = ff.gapAt i hi - f := by
  dsimp only [FlowForest.gapAt, FlowForest.afterRide, gapsAfterRide]
  have hne := edge_ne_succ hs2 i hi
  have hiG : i < ff.gaps.length := by simpa [ff.hlenG] using hi
  have hjG : (i + 1) % sRank < ff.gaps.length := by
    simpa [ff.hlenG] using ff.succ_lt i hi
  have hi1 : i < ((ff.gaps.set i (ff.gaps[i]'(hiG) - f)).set
      ((i + 1) % sRank) (ff.gaps[(i + 1) % sRank]'(hjG) + f)).length := by
    simpa [List.length_set] using hiG
  rw [List.getElem_set_ne (Ne.symm hne) hi1]
  exact List.getElem_set_self (by simpa [List.length_set] using hiG)

theorem afterRide_port_ride (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi) :
    (ff.afterRide i f hi hs2 hf).portAt ((i + 1) % sRank) (ff.succ_lt i hi) = 0 := by
  dsimp only [FlowForest.portAt, FlowForest.afterRide]
  simp [portsAfterRide, List.getElem_mapIdx]

/-- Residual EmptyBehind at 0 after riding edge i. -/
theorem realizes_after_gapRide_empty_ridden (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) (hGn : ff.gapAt i hi < n) :
    EmptyBehind
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      ((ff.afterRide i f hi hs2 hf).portAt ((i + 1) % sRank)
        ((ff.afterRide i f hi hs2 hf).succ_lt i hi))
      ((ff.afterRide i f hi hs2 hf).gapAt i hi) := by
  intro j hj
  set σ := gapRideStepAtFF ff i f hi hf0 hfn
  set s₁ := run F s σ.toSpec.toRide.word
  set ff₁ := ff.afterRide i f hi hs2 hf
  have hport := afterRide_port_ride ff i f hi hs2 hf
  have hgap := afterRide_gap_ride ff i f hi hs2 hf
  rw [hport]
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  set G := ff.gapAt i hi
  have hj' : j < G - f := by
    have := hgap
    -- ff₁.gapAt = G - f
    change j < ff₁.gapAt i hi at hj
    rwa [this] at hj
  have hemptyG : EmptyBehind s.placed v G := hR.2 i hi
  set e := v - (G : ZMod n) + ↑j
  have horig : s.placed e = none := by simpa [e] using hemptyG j (Nat.lt_of_lt_of_le hj' (Nat.sub_le _ _))
  have hready := gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf
  have hvσ : σ.v = v := rfl
  have hfσ : σ.f = f := rfl
  have hidx : (0 : ZMod n) - ↑(G - f) + ↑j = e - v + ↑f := by
    have hcast : ((G - f : ℕ) : ZMod n) = ↑G - ↑f := by rw [Nat.cast_sub hf]
    simp only [e, hcast]; ring
  have hoff : ¬ InCorridor f (rotFrame v e) := by
    intro ⟨t, htbound, heq⟩
    have hrf : rotFrame v e = (1 : ZMod n) - ↑G + ↑j := by
      simp [rotFrame, e]; ring
    rw [hrf] at heq
    have hsum : ((j + f : ℕ) : ZMod n) = ((G + t : ℕ) : ZMod n) := by
      have h1 : ↑j + ↑f = ((1 : ZMod n) - ↑G + ↑j) + ↑G + ↑f - 1 := by ring
      rw [heq] at h1
      have h2 : (1 : ZMod n) - ↑f + ↑t + ↑G + ↑f - 1 = ↑G + ↑t := by ring
      rw [h2] at h1
      simpa [Nat.cast_add] using h1
    have hmod : j + f ≡ G + t [MOD n] :=
      (ZMod.natCast_eq_natCast_iff (j + f) (G + t) n).mp hsum
    have hjfn : j + f < n := by omega
    by_cases hGt : G + t < n
    · have : j + f = G + t := Nat.ModEq.eq_of_lt_of_lt hmod hjfn hGt
      omega
    · have hge : n ≤ G + t := by omega
      have hsublt : G + t - n < n := by omega
      have hmodval : (G + t) % n = G + t - n := by
        have hx : G + t = n + (G + t - n) := by omega
        rw [hx]
        simp [Nat.mod_eq_of_lt hsublt]
      have hmod' : (j + f) % n = (G + t) % n := hmod
      rw [Nat.mod_eq_of_lt hjfn, hmodval] at hmod'
      omega
  have hpres := empty_preserved_off_corridor hn F s σ hready e horig
    (by simpa [hvσ, hfσ] using hoff)
  have hfinal : s₁.placed (e - v + ↑f) = none := by
    simpa [s₁, hvσ, hfσ] using hpres
  -- goal: s₁.placed (0 - ↑(ff₁.gapAt) + ↑j) = none
  have hgap' : ff₁.gapAt i hi = G - f := hgap
  have : (0 : ZMod n) - ↑(ff₁.gapAt i hi) + ↑j = e - v + ↑f := by
    rw [hgap']; exact hidx
  rw [this]; exact hfinal


theorem afterRide_port_other (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (k : ℕ) (hk : k < sRank) (hne : k ≠ (i + 1) % sRank) :
    (ff.afterRide i f hi hs2 hf).portAt k hk =
      ff.portAt k hk - ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi) + ↑f := by
  dsimp only [FlowForest.portAt, FlowForest.afterRide]
  simp [portsAfterRide, List.getElem_mapIdx, hne]

/-- Full restore: ports proved; EmptyBehind via hyp on non-ridden edges + ridden lemma. -/
theorem realizes_after_gapRide (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) (hGn : ff.gapAt i hi < n)
    (hGapsOther : let σ := gapRideStepAtFF ff i f hi hf0 hfn
      let s₁ := run F s σ.toSpec.toRide.word
      let ff₁ := ff.afterRide i f hi hs2 hf
      ∀ k : ℕ, (hk : k < sRank) → k ≠ i →
        EmptyBehind s₁.placed
          (ff₁.portAt ((k + 1) % sRank) (ff₁.succ_lt k hk)) (ff₁.gapAt k hk)) :
    RealizesFlowForest
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      (ff.afterRide i f hi hs2 hf) := by
  refine ⟨realizes_after_gapRide_ports hn hs2 F s ff hR hD i f hi hf0 hfn hf, ?_⟩
  intro k hk
  by_cases hki : k = i
  · subst hki
    exact realizes_after_gapRide_empty_ridden hn hs2 F s ff hR k f hk hf0 hfn hf hGn
  · exact hGapsOther k hk hki


/-- Single-ride chain from a realizing forest (no afterRide gap hyp needed for validity). -/
theorem gapRideStepsValid_single_of_forest (_hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) :
    GapRideStepsValid F s [gapRideStepAtFF ff i f hi hf0 hfn] :=
  gapRideStepsValid_singleFF (n := n) _hn F s ff hR i f hi hf0 hfn hf

/-- From aligned `RealizesForestPorts`, one residual ride is corridor-ready. -/
theorem gapRideStepsValid_single_of_aligned (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin : ZMod n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts s.placed origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ fp.gap i hi) :
    GapRideStepsValid F s [gapRideStepAt fp origin i f hi hf0 hfn] :=
  ⟨gapRideStepAt_ready s.placed origin fp hR hA hpos hkle F s rfl i f hi hf0 hfn hf,
    trivial⟩



/-! ## GapsMatchPorts + afterRide PortsDistinct -/

def FlowForest.GapsMatchPorts (ff : FlowForest n sRank) : Prop :=
  ∀ i : ℕ, (hi : i < sRank) →
    ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi) =
      ff.portAt i hi + (↑(ff.gapAt i hi + 1) : ZMod n)

theorem afterRide_gap_other (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (k : ℕ) (hk : k < sRank)
    (hne_i : k ≠ i) (hne_j : k ≠ (i + 1) % sRank) :
    (ff.afterRide i f hi hs2 hf).gapAt k hk = ff.gapAt k hk := by
  dsimp only [FlowForest.gapAt, FlowForest.afterRide, gapsAfterRide]
  have hiG : i < ff.gaps.length := by simpa [ff.hlenG] using hi
  have hjG : (i + 1) % sRank < ff.gaps.length := by
    simpa [ff.hlenG] using ff.succ_lt i hi
  have hkG : k < ff.gaps.length := by simpa [ff.hlenG] using hk
  have hk2 : k < ((ff.gaps.set i (ff.gaps[i]'(hiG) - f)).set
      ((i + 1) % sRank) (ff.gaps[(i + 1) % sRank]'(hjG) + f)).length := by
    simpa [List.length_set] using hkG
  have hk1 : k < (ff.gaps.set i (ff.gaps[i]'(hiG) - f)).length := by
    simpa [List.length_set] using hkG
  rw [List.getElem_set_ne (l := ff.gaps.set i (ff.gaps[i]'(hiG) - f))
    (i := (i + 1) % sRank) (j := k) (Ne.symm hne_j) hk2]
  rw [List.getElem_set_ne (l := ff.gaps) (i := i) (j := k) (Ne.symm hne_i) hk1]

theorem afterRide_gap_grow (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi) :
    (ff.afterRide i f hi hs2 hf).gapAt ((i + 1) % sRank) (ff.succ_lt i hi) =
      ff.gapAt ((i + 1) % sRank) (ff.succ_lt i hi) + f := by
  dsimp only [FlowForest.gapAt, FlowForest.afterRide, gapsAfterRide]
  have hiG : i < ff.gaps.length := by simpa [ff.hlenG] using hi
  have hjG : (i + 1) % sRank < ff.gaps.length := by
    simpa [ff.hlenG] using ff.succ_lt i hi
  have hj2 : (i + 1) % sRank < ((ff.gaps.set i (ff.gaps[i]'(hiG) - f)).set
      ((i + 1) % sRank) (ff.gaps[(i + 1) % sRank]'(hjG) + f)).length := by
    simpa [List.length_set] using hjG
  simp [List.getElem_set_self hj2]

theorem succ_mod_inj {s a b : ℕ} (_hs : 1 ≤ s) (ha : a < s) (hb : b < s)
    (h : (a + 1) % s = (b + 1) % s) : a = b := by
  by_cases haS : a + 1 = s
  · by_cases hbS : b + 1 = s
    · omega
    · have ha0 : (a + 1) % s = 0 := by simp [haS]
      have hb0 : (b + 1) % s = b + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ha0, hb0] at h; omega
  · by_cases hbS : b + 1 = s
    · have ha0 : (a + 1) % s = a + 1 := Nat.mod_eq_of_lt (by omega)
      have hb0 : (b + 1) % s = 0 := by simp [hbS]
      rw [ha0, hb0] at h; omega
    · have ha0 : (a + 1) % s = a + 1 := Nat.mod_eq_of_lt (by omega)
      have hb0 : (b + 1) % s = b + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ha0, hb0] at h; omega

theorem afterRide_gapsMatchPorts_ridden (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (hM : ff.GapsMatchPorts) :
    let ff₁ := ff.afterRide i f hi hs2 hf
    ff₁.portAt ((i + 1) % sRank) (ff₁.succ_lt i hi) =
      ff₁.portAt i hi + ↑(ff₁.gapAt i hi + 1) := by
  set ff₁ := ff.afterRide i f hi hs2 hf
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  set G := ff.gapAt i hi
  have hvEq : v = ff.portAt i hi + ↑(G + 1) := hM i hi
  have hport_succ := afterRide_port_ride ff i f hi hs2 hf
  have hport_i' : ff₁.portAt i hi = ff.portAt i hi - v + ↑f := by
    simpa [v, ff₁] using afterRide_port_other ff i f hi hs2 hf i hi (edge_ne_succ hs2 i hi)
  have hgap' : ff₁.gapAt i hi = G - f := by
    simpa [G, ff₁] using afterRide_gap_ride ff i f hi hs2 hf
  dsimp
  rw [hport_succ, hport_i', hgap']
  -- goal: 0 = port i - v + f + ↑(G - f + 1)
  have hG : G = ff.gapAt i hi := rfl
  have : (0 : ZMod n) = ff.portAt i hi - v + ↑f + ↑(G - f + 1) := by
    have h1 : ((G - f + 1 : ℕ) : ZMod n) = ((G + 1 - f : ℕ) : ZMod n) := by congr 1; omega
    have h2 : ((G + 1 - f : ℕ) : ZMod n) = ↑(G + 1) - ↑f := Nat.cast_sub (by omega)
    rw [h1, h2, hvEq]
    ring
  exact this

theorem afterRide_gapsMatchPorts_grow (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (hM : ff.GapsMatchPorts) :
    let ff₁ := ff.afterRide i f hi hs2 hf
    let j := (i + 1) % sRank
    ff₁.portAt ((j + 1) % sRank) (ff₁.succ_lt j (ff.succ_lt i hi)) =
      ff₁.portAt j (ff.succ_lt i hi) + ↑(ff₁.gapAt j (ff.succ_lt i hi) + 1) := by
  set ff₁ := ff.afterRide i f hi hs2 hf
  set j := (i + 1) % sRank
  set v := ff.portAt j (ff.succ_lt i hi)
  set Gk := ff.gapAt j (ff.succ_lt i hi)
  have hj : j < sRank := ff.succ_lt i hi
  have hsucc_lt : ((j + 1) % sRank) < sRank := ff.succ_lt j hj
  have hsuccNe : (j + 1) % sRank ≠ j := Ne.symm (edge_ne_succ hs2 j hj)
  have hport_j := afterRide_port_ride ff i f hi hs2 hf
  have hne : (j + 1) % sRank ≠ (i + 1) % sRank := hsuccNe
  have hport_succ := afterRide_port_other ff i f hi hs2 hf
    ((j + 1) % sRank) hsucc_lt hne
  have hgap := afterRide_gap_grow ff i f hi hs2 hf
  dsimp
  change ff₁.portAt ((j + 1) % sRank) hsucc_lt =
    ff₁.portAt j hj + ↑(ff₁.gapAt j hj + 1)
  rw [show ff₁.portAt j hj = 0 from hport_j]
  rw [hport_succ]
  rw [show ff₁.gapAt j hj = Gk + f from hgap]
  have hMk := hM j hj
  have hcast : ((Gk + f + 1 : ℕ) : ZMod n) = ↑(Gk + 1) + ↑f := by push_cast; ring
  have hpEq : ff.portAt ((j + 1) % sRank) hsucc_lt = v + ↑(Gk + 1) := by
    simpa [v, Gk] using hMk
  rw [hpEq, hcast]; ring

theorem afterRide_gapsMatchPorts_rigid (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (hM : ff.GapsMatchPorts)
    (k : ℕ) (hk : k < sRank) (hne_i : k ≠ i) (hne_j : k ≠ (i + 1) % sRank) :
    let ff₁ := ff.afterRide i f hi hs2 hf
    ff₁.portAt ((k + 1) % sRank) (ff₁.succ_lt k hk) =
      ff₁.portAt k hk + ↑(ff₁.gapAt k hk + 1) := by
  set ff₁ := ff.afterRide i f hi hs2 hf
  have hsuccNe : (k + 1) % sRank ≠ (i + 1) % sRank := fun heq =>
    hne_i (succ_mod_inj (by omega) hk hi heq)
  have hport_k := afterRide_port_other ff i f hi hs2 hf k hk hne_j
  have hport_succ := afterRide_port_other ff i f hi hs2 hf
    ((k + 1) % sRank) (ff.succ_lt k hk) hsuccNe
  have hgap := afterRide_gap_other ff i f hi hs2 hf k hk hne_i hne_j
  dsimp
  rw [hport_succ, hport_k, hgap]
  have hMk := hM k hk
  rw [hMk]; ring

theorem afterRide_gapsMatchPorts (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (hM : ff.GapsMatchPorts) :
    (ff.afterRide i f hi hs2 hf).GapsMatchPorts := by
  intro k hk
  by_cases hkeq : k = i
  · have h := afterRide_gapsMatchPorts_ridden ff i f hi hs2 hf hM
    simp only [hkeq]; exact h
  · by_cases hkg : k = (i + 1) % sRank
    · have h := afterRide_gapsMatchPorts_grow ff i f hi hs2 hf hM
      simp only [hkg]; exact h
    · exact afterRide_gapsMatchPorts_rigid ff i f hi hs2 hf hM k hk hkeq hkg

theorem afterRide_portsDistinct
    {pl : Placement n (Finset (ZMod n))}
    (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf : f ≤ ff.gapAt i hi)
    (hD : ff.PortsDistinct) (hR : RealizesFlowForest pl ff)
    (hf0 : 1 ≤ f) :
    (ff.afterRide i f hi hs2 hf).PortsDistinct := by
  intro a b ha hb hne heq
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  set ff₁ := ff.afterRide i f hi hs2 hf
  by_cases haR : a = (i + 1) % sRank <;> by_cases hbR : b = (i + 1) % sRank
  · exact hne (haR.trans hbR.symm)
  · have hpa : ff₁.portAt a ha = 0 := by
      subst haR; exact afterRide_port_ride ff i f hi hs2 hf
    have hpb : ff₁.portAt b hb = ff.portAt b hb - v + ↑f :=
      afterRide_port_other ff i f hi hs2 hf b hb hbR
    rw [hpa, hpb] at heq
    have hp : ff.portAt b hb = v - ↑f := by
      calc
        ff.portAt b hb = ff.portAt b hb - v + ↑f + v - ↑f := by ring
        _ = 0 + v - ↑f := by rw [← heq]
        _ = v - ↑f := by ring
    have hempty := (hR.emptyBehind_le i hi f hf) 0 (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hf0)
    have hroot := hR.1 b hb
    have hempty' : pl (v - (f : ZMod n)) = none := by simpa using hempty
    rw [← hp, hroot] at hempty'
    exact absurd hempty' (Option.some_ne_none _)
  · have hpb : ff₁.portAt b hb = 0 := by
      subst hbR; exact afterRide_port_ride ff i f hi hs2 hf
    have hpa : ff₁.portAt a ha = ff.portAt a ha - v + ↑f :=
      afterRide_port_other ff i f hi hs2 hf a ha haR
    rw [hpa, hpb] at heq
    have hp : ff.portAt a ha = v - ↑f := by
      calc
        ff.portAt a ha = ff.portAt a ha - v + ↑f + v - ↑f := by ring
        _ = 0 + v - ↑f := by rw [heq]
        _ = v - ↑f := by ring
    have hempty := (hR.emptyBehind_le i hi f hf) 0 (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hf0)
    have hroot := hR.1 a ha
    have hempty' : pl (v - (f : ZMod n)) = none := by simpa using hempty
    rw [← hp, hroot] at hempty'
    exact absurd hempty' (Option.some_ne_none _)
  · have hpa := afterRide_port_other ff i f hi hs2 hf a ha haR
    have hpb := afterRide_port_other ff i f hi hs2 hf b hb hbR
    rw [hpa, hpb] at heq
    apply hD a b ha hb hne
    calc
      ff.portAt a ha = ff.portAt a ha - v + ↑f + v - ↑f := by ring
      _ = ff.portAt b hb - v + ↑f + v - ↑f := by rw [heq]
      _ = ff.portAt b hb := by ring

theorem inCorridor_rotFrame_iff (v : ZMod n) (f : ℕ) (e : ZMod n) :
    InCorridor f (rotFrame v e) ↔
      ∃ t : ℕ, t ≤ f ∧ e = v - (f : ZMod n) + ↑t := by
  constructor
  · intro ⟨t, ht, heq⟩
    refine ⟨t, ht, ?_⟩
    simp only [rotFrame] at heq
    calc
      e = (e - v + 1) + v - 1 := by ring
      _ = (1 - ↑f + ↑t) + v - 1 := by rw [heq]
      _ = v - ↑f + ↑t := by ring
  · intro ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    simp only [rotFrame, he]
    ring

theorem ofAligned_gapsMatchPorts (fp : ForestPorts n sRank) (origin : ZMod n)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k) (hA : fp.Aligned) :
    (FlowForest.ofAligned fp origin hpos).GapsMatchPorts := by
  intro i hi
  have hA' := hA i hi
  dsimp [FlowForest.GapsMatchPorts, FlowForest.portAt, FlowForest.gapAt,
    FlowForest.ofAligned, ForestPorts.gap, ForestPorts.sizeAt, ForestPorts.portAt]
  dsimp [ForestPorts.portAt, ForestPorts.sizeAt] at hA'
  have hlen : i < fp.sizes.length := by simpa [fp.hlenS] using hi
  have hposi : 1 ≤ fp.sizes[i]'hlen := hpos _ (List.getElem_mem hlen)
  have hsz : ((fp.sizes[i]'hlen - 1 + 1 : ℕ) : ZMod n) = ↑(fp.sizes[i]'hlen) := by
    congr 1; omega
  simp only [List.getElem_map]
  calc
    fp.ports[((i + 1) % sRank)]'(by simpa [fp.hlenP] using Nat.mod_lt _ (Nat.pos_of_ne_zero (ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 0) fp.hs))))
        = fp.ports[i]'(by simpa [fp.hlenP] using hi) + ↑(fp.sizes[i]'hlen) := hA'
    _ = fp.ports[i]'(by simpa [fp.hlenP] using hi) + ↑(fp.sizes[i]'hlen - 1 + 1) := by rw [← hsz]


/-! ## cumGap / emptyBehind sites -/

theorem portsDistinct_card_le (ff : FlowForest n sRank) (hD : ff.PortsDistinct) :
    sRank ≤ n := by
  have himg : (univ.image fun i : Fin sRank => ff.portAt i.val i.isLt).card = sRank := by
    refine (card_image_of_injective univ ?_).trans ?_
    · intro a b h; exact Fin.ext (by by_contra hne; exact (hD a.val b.val a.isLt b.isLt hne) h)
    · simp [card_univ, Fintype.card_fin]
  have hle := card_le_univ (univ.image fun i : Fin sRank => ff.portAt i.val i.isLt)
  have hn : (univ : Finset (ZMod n)).card = n := by simp [card_univ, ZMod.card]
  have hcard := himg
  -- #image ≤ #univ = n, #image = sRank
  have : sRank ≤ (univ : Finset (ZMod n)).card := by
    calc sRank = (univ.image fun i : Fin sRank => ff.portAt i.val i.isLt).card := hcard.symm
      _ ≤ _ := hle
  omega

def cumGap (ff : FlowForest n sRank) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      cumGap ff k + (if h : k < sRank then ff.gapAt k h + 1 else 0)

theorem cumGap_succ (ff : FlowForest n sRank) (k : ℕ) (hk : k < sRank) :
    cumGap ff (k + 1) = cumGap ff k + (ff.gapAt k hk + 1) := by
  simp [cumGap, hk]

theorem cumGap_take (ff : FlowForest n sRank) :
    ∀ m (hm : m ≤ sRank), cumGap ff m = (ff.gaps.take m).sum + m := by
  intro m hm
  induction m with
  | zero => simp [cumGap]
  | succ m ih =>
      have hm' : m ≤ sRank := by omega
      have hm'' : m < sRank := by omega
      have hidx : m < ff.gaps.length := by have := ff.hlenG; omega
      have htake := List.take_succ_eq_append_getElem (l := ff.gaps) (i := m) hidx
      rw [cumGap_succ ff m hm'', ih hm', htake]
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, FlowForest.gapAt]
      abel

theorem cumGap_sRank (ff : FlowForest n sRank) (hD : ff.PortsDistinct) :
    cumGap ff sRank = n := by
  have hlen := ff.hlenG
  have hloop := cumGap_take ff sRank le_rfl
  have htakeall : ff.gaps.take sRank = ff.gaps := by
    simp [hlen]
  have hsle := portsDistinct_card_le ff hD
  have hsumG := ff.hsumG
  calc cumGap ff sRank = (ff.gaps.take sRank).sum + sRank := hloop
    _ = ff.gaps.sum + sRank := by rw [htakeall]
    _ = (n - sRank) + sRank := by rw [hsumG]
    _ = n := Nat.sub_add_cancel hsle

theorem port_eq_cum (ff : FlowForest n sRank) (hM : ff.GapsMatchPorts)
    (h0 : 0 < sRank) (k : ℕ) (hk : k < sRank) :
    ff.portAt k hk = ff.portAt 0 h0 + ↑(cumGap ff k) := by
  induction k with
  | zero => simp [cumGap]
  | succ k ih =>
      have hk' : k < sRank := Nat.lt_of_succ_lt hk
      have ih' := ih hk'
      have hmod : (k + 1) % sRank = k + 1 := Nat.mod_eq_of_lt hk
      have hMk := hM k hk'
      have hport : ff.portAt (k + 1) hk =
          ff.portAt k hk' + ↑(ff.gapAt k hk' + 1) := by
        -- rewrite goal to match hMk
        have hs := ff.succ_lt k hk'
        have : ff.portAt (k + 1) hk = ff.portAt ((k + 1) % sRank) hs := by
          congr 1; exact hmod.symm
        rw [this, hMk]
      rw [hport, ih', cumGap_succ ff k hk']
      push_cast; ring

theorem emptyBehind_site_of_match (ff : FlowForest n sRank) (hM : ff.GapsMatchPorts)
    (k : ℕ) (hk : k < sRank) (j : ℕ) :
    ff.portAt ((k + 1) % sRank) (ff.succ_lt k hk) - ↑(ff.gapAt k hk) + ↑j =
      ff.portAt k hk + ↑(j + 1) := by
  have h := hM k hk
  have hG : ((ff.gapAt k hk + 1 : ℕ) : ZMod n) = ↑(ff.gapAt k hk) + 1 := by push_cast; rfl
  calc
    _ = (ff.portAt k hk + ↑(ff.gapAt k hk + 1)) - ↑(ff.gapAt k hk) + ↑j := by rw [h]
    _ = ff.portAt k hk + ↑(j + 1) := by rw [hG]; push_cast; ring


/-! ## Foreign EmptyBehind off-corridor -/

theorem cumGap_le_mono (ff : FlowForest n sRank) :
    ∀ a b, a ≤ b → b ≤ sRank → cumGap ff a ≤ cumGap ff b := by
  intro a b hab hb
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
  | succ b ih =>
      by_cases ha : a = b + 1
      · subst ha; exact le_rfl
      · have hab' : a ≤ b := by omega
        have hb' : b ≤ sRank := by omega
        have hle := ih hab' hb'
        by_cases hbs : b < sRank
        · rw [cumGap_succ ff b hbs]; omega
        · omega

theorem cumGap_lt (ff : FlowForest n sRank) (hD : ff.PortsDistinct)
    (k : ℕ) (hk : k < sRank) : cumGap ff k < n := by
  have hfull := cumGap_sRank ff hD
  have hle := cumGap_le_mono ff (k + 1) sRank (by omega) le_rfl
  have hsucc := cumGap_succ ff k hk
  have : cumGap ff k < cumGap ff (k + 1) := by omega
  omega

theorem cumGap_succ_le (ff : FlowForest n sRank) (hD : ff.PortsDistinct)
    (k : ℕ) (hk : k < sRank) : cumGap ff (k + 1) ≤ n := by
  have hfull := cumGap_sRank ff hD
  exact (cumGap_le_mono ff (k + 1) sRank (by omega) le_rfl).trans (le_of_eq hfull)

theorem foreign_empty_off_corridor
    (ff : FlowForest n sRank) (hM : ff.GapsMatchPorts) (hD : ff.PortsDistinct)
    (pl : Placement n (Finset (ZMod n))) (hR : RealizesFlowForest pl ff)
    (i f : ℕ) (hi : i < sRank) (_hf0 : 1 ≤ f) (hf : f ≤ ff.gapAt i hi)
    (k : ℕ) (hk : k < sRank) (hne : k ≠ i)
    (j : ℕ) (hj : j < ff.gapAt k hk) :
    ¬ InCorridor f (rotFrame (ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi))
        (ff.portAt ((k + 1) % sRank) (ff.succ_lt k hk) - ↑(ff.gapAt k hk) + ↑j)) := by
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  set e := ff.portAt ((k + 1) % sRank) (ff.succ_lt k hk) - ↑(ff.gapAt k hk) + ↑j
  intro hC
  obtain ⟨t, ht, heq⟩ := (inCorridor_rotFrame_iff v f e).mp hC
  have he : e = v - ↑f + ↑t := heq
  have heSite : e = ff.portAt k hk + ↑(j + 1) := emptyBehind_site_of_match ff hM k hk j
  by_cases htf : t = f
  · subst htf
    have hev : e = v := by simp [he]
    have hempty : pl e = none := by simpa [e] using hR.2 k hk j hj
    have hocc := hR.1 ((i + 1) % sRank) (ff.succ_lt i hi)
    change pl v = some _ at hocc
    rw [← hev, hempty] at hocc
    exact (Option.some_ne_none _).symm hocc
  · have htlt : t < f := by omega
    have h0 : 0 < sRank := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have hp0k := port_eq_cum ff hM h0 k hk
    have hvCum : v = ff.portAt 0 h0 + ↑(cumGap ff (i + 1)) := by
      by_cases hlt : i + 1 < sRank
      · have hpc := port_eq_cum ff hM h0 (i + 1) hlt
        have hmod : (i + 1) % sRank = i + 1 := Nat.mod_eq_of_lt hlt
        -- v = portAt ((i+1)%s) = portAt (i+1) = port0 + cumGap(i+1)
        simp only [v]
        have hv' : ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi) =
            ff.portAt (i + 1) hlt := by
          congr 1
        rw [hv', hpc]
      · have hiEq : i + 1 = sRank := by omega
        have hmod : (i + 1) % sRank = 0 := by simp [hiEq]
        have hcum : cumGap ff (i + 1) = n := by rw [hiEq, cumGap_sRank ff hD]
        simp only [v]
        have hport : ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi) = ff.portAt 0 h0 := by
          simp [hmod]
        rw [hport, hcum]; simp
    have hLeft : e = ff.portAt 0 h0 + ↑(cumGap ff k + (j + 1)) := by
      rw [heSite, hp0k]; push_cast; ring
    have hRight : e = ff.portAt 0 h0 + (↑(cumGap ff (i + 1)) - ↑f + ↑t) := by
      rw [he, hvCum]; ring
    have hZ : (↑(cumGap ff k + (j + 1)) : ZMod n) =
        ↑(cumGap ff (i + 1)) - ↑f + ↑t := by
      have h := hLeft.symm.trans hRight
      -- port0 + A = port0 + B → A = B
      exact add_left_cancel (a := ff.portAt 0 h0) h
    have hf_le_cum : f ≤ cumGap ff (i + 1) := by
      rw [cumGap_succ ff i hi]; omega
    have hRightNat : (↑(cumGap ff (i + 1)) - ↑f + ↑t : ZMod n) =
        ↑(cumGap ff (i + 1) - f + t) := by
      rw [← Nat.cast_sub hf_le_cum, ← Nat.cast_add]
    rw [hRightNat] at hZ
    have hLlt : cumGap ff k + (j + 1) < n := by
      have hcumk := cumGap_lt ff hD k hk
      have hsucc := cumGap_succ ff k hk
      have hle := cumGap_succ_le ff hD k hk
      omega
    have hRlt : cumGap ff (i + 1) - f + t < n := by
      have hle := cumGap_succ_le ff hD i hi
      omega
    have hNat : cumGap ff k + (j + 1) = cumGap ff (i + 1) - f + t :=
      Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ n).mp hZ) hLlt hRlt
    have hLhi : cumGap ff k + (j + 1) ≤ cumGap ff (k + 1) := by
      rw [cumGap_succ ff k hk]; omega
    have hRlo : cumGap ff i < cumGap ff (i + 1) - f + t := by
      rw [cumGap_succ ff i hi]; omega
    have hRhi : cumGap ff (i + 1) - f + t ≤ cumGap ff (i + 1) := by omega
    rcases lt_trichotomy k i with hki | rfl | hik
    · have hmid := cumGap_le_mono ff (k + 1) i (by omega) (Nat.le_of_lt hi)
      omega
    · exact hne rfl
    · have hmid := cumGap_le_mono ff (i + 1) k (by omega) (Nat.le_of_lt hk)
      omega


theorem realizes_after_gapRide_empty_rigid (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi)
    (k : ℕ) (hk : k < sRank) (hne_i : k ≠ i) (hne_j : k ≠ (i + 1) % sRank) :
    EmptyBehind
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      ((ff.afterRide i f hi hs2 hf).portAt ((k + 1) % sRank)
        ((ff.afterRide i f hi hs2 hf).succ_lt k hk))
      ((ff.afterRide i f hi hs2 hf).gapAt k hk) := by
  intro j hj
  set σ := gapRideStepAtFF ff i f hi hf0 hfn
  set s₁ := run F s σ.toSpec.toRide.word
  set ff₁ := ff.afterRide i f hi hs2 hf
  set v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  set G := ff.gapAt k hk
  have hgap : ff₁.gapAt k hk = G := afterRide_gap_other ff i f hi hs2 hf k hk hne_i hne_j
  have hsuccNe : (k + 1) % sRank ≠ (i + 1) % sRank := fun heq =>
    hne_i (succ_mod_inj (by omega) hk hi heq)
  have hport : ff₁.portAt ((k + 1) % sRank) (ff₁.succ_lt k hk) =
      ff.portAt ((k + 1) % sRank) (ff.succ_lt k hk) - v + ↑f :=
    afterRide_port_other ff i f hi hs2 hf _ _ hsuccNe
  -- goal site: port' - gap' + j = old_e - v + f
  have hjG : j < G := by rwa [hgap] at hj
  set e := ff.portAt ((k + 1) % sRank) (ff.succ_lt k hk) - ↑G + ↑j
  have horig : s.placed e = none := by
    simpa [e, G] using hR.2 k hk j hjG
  have hidx : ff₁.portAt ((k + 1) % sRank) (ff₁.succ_lt k hk) - ↑(ff₁.gapAt k hk) + ↑j =
      e - v + ↑f := by
    rw [hport, hgap]; simp only [e]; ring
  have hready := gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf
  have hoff : ¬ InCorridor f (rotFrame v e) := by
    simpa [v, e, G] using foreign_empty_off_corridor ff hM hD s.placed hR i f hi hf0 hf k hk hne_i j hjG
  have hpres := empty_preserved_off_corridor hn F s σ hready e horig
    (by simpa [σ, gapRideStepAtFF, v] using hoff)
  have : s₁.placed (e - v + ↑f) = none := by
    simpa [s₁, σ, gapRideStepAtFF, v] using hpres
  rw [hidx]; exact this


/-- Under `GapsMatchPorts`, only the growth edge needs an EmptyBehind hyp. -/
theorem realizes_after_gapRide_of_match (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) (hGn : ff.gapAt i hi < n)
    (hGapsGrow : let σ := gapRideStepAtFF ff i f hi hf0 hfn
      let s₁ := run F s σ.toSpec.toRide.word
      let ff₁ := ff.afterRide i f hi hs2 hf
      let j := (i + 1) % sRank
      EmptyBehind s₁.placed
        (ff₁.portAt ((j + 1) % sRank) (ff₁.succ_lt j (ff.succ_lt i hi)))
        (ff₁.gapAt j (ff.succ_lt i hi))) :
    RealizesFlowForest
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      (ff.afterRide i f hi hs2 hf) := by
  refine realizes_after_gapRide hn hs2 F s ff hR hD i f hi hf0 hfn hf hGn ?_
  dsimp
  intro k hk hki
  by_cases hkg : k = (i + 1) % sRank
  · subst hkg; exact hGapsGrow
  · exact realizes_after_gapRide_empty_rigid hn hs2 F s ff hR hD hM i f hi hf0 hfn hf k hk hki hkg


/-! ## Growth-edge EmptyBehind + unconditional restore -/

theorem not_inCorridor_two (k : ℕ) (hk : k + 1 < n) :
    ¬ InCorridor k ((2 : ℕ) : ZMod n) := by
  intro ⟨t, ht, heq⟩
  have hsum : ((2 + k : ℕ) : ZMod n) = ((1 + t : ℕ) : ZMod n) := by
    have h1 : (2 : ZMod n) + ↑k = (1 - ↑k + ↑t) + ↑k := by
      rw [show (2 : ZMod n) = 1 - ↑k + ↑t from heq]
    have h2 : (1 : ZMod n) - ↑k + ↑t + ↑k = ↑(1 + t) := by push_cast; ring
    rw [h2] at h1
    simpa [Nat.cast_add] using h1
  have hmod : 2 + k ≡ 1 + t [MOD n] :=
    (ZMod.natCast_eq_natCast_iff (2 + k) (1 + t) n).mp hsum
  have ht1n : 1 + t < n := by omega
  have hmodR : (1 + t) % n = 1 + t := Nat.mod_eq_of_lt ht1n
  have hmodL : (2 + k) % n = 1 + t := by rw [← hmodR]; exact hmod
  by_cases hlt : 2 + k < n
  · have : 2 + k = 1 + t := by rwa [Nat.mod_eq_of_lt hlt] at hmodL
    omega
  · have hge : n ≤ 2 + k := by omega
    have hle : 2 + k ≤ n := by omega
    have heqN : 2 + k = n := by omega
    rw [heqN, Nat.mod_self] at hmodL
    omega

theorem after_dp_site_two_empty (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (k : ℕ)
    (h : OpenSlideInv s.placed B (k + 1)) (_hk : 1 ≤ k) :
    (run F s [.d, .p]).placed (2 : ZMod n) = none := by
  have hdp : (run F s [.d, .p]).placed =
      rotate 1 (fusionPlacement s.placed) := by
    simp [run, step, stepDefect_placed]
  rw [hdp]
  simp only [rotate]
  have hidx : (2 : ZMod n) - 1 = 1 := by ring
  rw [hidx]
  have hne0 : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  simp [fusionPlacement, hne0]

theorem openSlide_rideWord_empties (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (k : ℕ)
    (h : OpenSlideInv s.placed B k) :
    ∀ r : ℕ, 1 ≤ r → r ≤ k → (run F s (rideWord k)).placed (r : ZMod n) = none := by
  induction k generalizing s with
  | zero => intro r hr1 hrk; omega
  | succ k ih =>
      intro r hr1 hrk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hr : r = 1 := by omega
        subst hr
        simpa using (openSlide_rideWord_spec hn F s B 1 h).2.2
      · have hw : rideWord (k + 1) = [.d, .p] ++ rideWord k :=
          rideWord_succ_of_pos k hkpos
        rw [hw, run_append]
        have hslide : OpenSlideInv (run F s [.d, .p]).placed B k := by
          have hs := OpenSlideInv.slide (n := n) hn (s := s.placed) h (by omega)
          have hdp : (run F s [.d, .p]).placed =
              rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rwa [hdp]
        by_cases hrle : r ≤ k
        · exact ih (run F s [.d, .p]) hslide r hr1 hrle
        · have hrEq : r = k + 1 := by omega
          subst hrEq
          have hq := not_inCorridor_two k h.k_lt
          have at2 := after_dp_site_two_empty hn F s B k h hkpos
          have hpres := openSlide_preserves_off hn F (run F s [.d, .p]) B k hslide
            (2 : ZMod n) hq
          have hidx : (2 : ZMod n) + ↑(k - 1) = ↑(k + 1) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            push_cast; ring
          rw [← hidx, hpres, at2]

/-- Growth-edge EmptyBehind after open ride. -/
theorem realizes_after_gapRide_empty_grow (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) :
    EmptyBehind
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      ((ff.afterRide i f hi hs2 hf).portAt ((((i + 1) % sRank) + 1) % sRank)
        ((ff.afterRide i f hi hs2 hf).succ_lt ((i + 1) % sRank) (ff.succ_lt i hi)))
      ((ff.afterRide i f hi hs2 hf).gapAt ((i + 1) % sRank) (ff.succ_lt i hi)) := by
  intro t ht
  set σ := gapRideStepAtFF ff i f hi hf0 hfn
  set s₁ := run F s σ.toSpec.toRide.word
  set ff₁ := ff.afterRide i f hi hs2 hf
  set jEd := (i + 1) % sRank
  set v := ff.portAt jEd (ff.succ_lt i hi)
  set Gk := ff.gapAt jEd (ff.succ_lt i hi)
  have hj : jEd < sRank := ff.succ_lt i hi
  have hgap : ff₁.gapAt jEd hj = Gk + f := afterRide_gap_grow ff i f hi hs2 hf
  have hsuccNe : (jEd + 1) % sRank ≠ (i + 1) % sRank :=
    Ne.symm (edge_ne_succ hs2 jEd hj)
  have hport : ff₁.portAt ((jEd + 1) % sRank) (ff₁.succ_lt jEd hj) =
      ff.portAt ((jEd + 1) % sRank) (ff.succ_lt jEd hj) - v + ↑f :=
    afterRide_port_other ff i f hi hs2 hf _ _ hsuccNe
  have ht' : t < Gk + f := by rwa [hgap] at ht
  -- Rewrite target site
  have hMk := hM jEd hj
  have hpEq : ff.portAt ((jEd + 1) % sRank) (ff.succ_lt jEd hj) = v + ↑(Gk + 1) := by
    simpa [v, Gk] using hMk
  have hsite : ff₁.portAt ((jEd + 1) % sRank) (ff₁.succ_lt jEd hj) - ↑(ff₁.gapAt jEd hj) + ↑t =
      ↑(t + 1) := by
    rw [hport, hgap, hpEq]; push_cast; ring
  rw [hsite]
  -- Need s₁.placed ↑(t+1) = none for t < Gk+f
  by_cases htf : t < f
  · -- lower: sites 1..f via openSlide_rideWord_empties after rot
    have hready := gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf
    have hopen := GapRideStep.openSlide hn F s σ hready
    have hrun : s₁ = run F (run F s (pWord σ.rot)) (rideWord σ.f) := by
      dsimp [s₁]
      simp only [GapRideStep.toSpec, OpenRideSpec.toRide, FlowRide.word]
      rw [run_append]
    have hfσ : σ.f = f := rfl
    rw [hrun, hfσ]
    have hempties := openSlide_rideWord_empties hn F (run F s (pWord σ.rot)) σ.B f
      (by simpa [hfσ] using hopen)
    exact hempties (t + 1) (by omega) (by omega)
  · -- upper: t ≥ f, reindex u = t-f < Gk, empty_preserved
    have hge : f ≤ t := by omega
    set u := t - f with huDef
    have hu : u < Gk := by omega
    have hne_ji : jEd ≠ i := Ne.symm (edge_ne_succ hs2 i hi)
    set e := ff.portAt ((jEd + 1) % sRank) (ff.succ_lt jEd hj) - ↑Gk + ↑u
    have horig : s.placed e = none := by
      simpa [e, Gk] using hR.2 jEd hj u hu
    have hready := gapRideStepAtFF_ready s.placed ff hR F s rfl i f hi hf0 hfn hf
    have hoff : ¬ InCorridor f (rotFrame v e) :=
      foreign_empty_off_corridor ff hM hD s.placed hR i f hi hf0 hf jEd hj hne_ji u hu
    have hpres := empty_preserved_off_corridor hn F s σ hready e horig
      (by simpa [σ, gapRideStepAtFF, v, jEd] using hoff)
    -- e - v + f = ↑(t+1)?
    -- e = port_succ - Gk + u = v + Gk + 1 - Gk + u = v + u + 1
    -- e - v + f = u + 1 + f = t + 1
    have hidx : e - v + ↑f = ↑(t + 1) := by
      have he2 : e = v + ↑(u + 1) := by
        simp only [e]; rw [hpEq]; push_cast; ring
      have htu : t = u + f := by omega
      rw [he2, htu]
      push_cast; ring
    have : s₁.placed (e - v + ↑f) = none := by
      simpa [s₁, σ, gapRideStepAtFF, v, jEd] using hpres
    rwa [hidx] at this

/-- Full Ready restore after one open ride (GapsMatchPorts): no EmptyBehind hyp. -/
theorem realizes_after_gapRide_uncond (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) (hGn : ff.gapAt i hi < n) :
    RealizesFlowForest
      (run F s (gapRideStepAtFF ff i f hi hf0 hfn).toSpec.toRide.word).placed
      (ff.afterRide i f hi hs2 hf) :=
  realizes_after_gapRide_of_match hn hs2 F s ff hR hD hM i f hi hf0 hfn hf hGn
    (realizes_after_gapRide_empty_grow hn hs2 F s ff hR hD hM i f hi hf0 hfn hf)

/-! ## Multi-ride chain from fitting flows (fin_words) -/

theorem gapAt_le_sum (ff : FlowForest n sRank) (i : ℕ) (hi : i < sRank) :
    ff.gapAt i hi ≤ ff.gaps.sum := by
  unfold FlowForest.gapAt
  exact List.le_sum_of_mem (List.getElem_mem _)

theorem gapAt_lt_n (ff : FlowForest n sRank) (hD : ff.PortsDistinct)
    (i : ℕ) (hi : i < sRank) : ff.gapAt i hi < n := by
  have h1 := gapAt_le_sum ff i hi
  have h2 := ff.hsumG
  have h3 : 0 < sRank := by omega
  have h4 := portsDistinct_card_le ff hD
  omega

/-- Ride list whose flows fit the *current* (evolving) gaps. -/
def RidesFit (hs2 : 2 ≤ sRank) : FlowForest n sRank → List (ℕ × ℕ) → Prop
  | _, [] => True
  | ff, (i, f) :: rest =>
      ∃ (hi : i < sRank) (_ : 1 ≤ f) (_ : f < n) (hf : f ≤ ff.gapAt i hi),
        RidesFit hs2 (ff.afterRide i f hi hs2 hf) rest

/-- Steps generated by a fitting ride list. -/
noncomputable def ridesSteps (hs2 : 2 ≤ sRank) :
    (ff : FlowForest n sRank) → (rides : List (ℕ × ℕ)) → RidesFit hs2 ff rides →
      List (GapRideStep n)
  | _, [], _ => []
  | ff, (i, f) :: rest, h =>
      have hi : i < sRank := h.choose
      have hf0 : 1 ≤ f := h.choose_spec.choose
      have hfn : f < n := h.choose_spec.choose_spec.choose
      have hf : f ≤ ff.gapAt i hi := h.choose_spec.choose_spec.choose_spec.choose
      gapRideStepAtFF ff i f hi hf0 hfn ::
        ridesSteps hs2 (ff.afterRide i f hi hs2 hf) rest
          h.choose_spec.choose_spec.choose_spec.choose_spec

/-- Unconditional multi-ride chain from the three invariants. -/
theorem flowForestRideChain_of_fit (hn : 2 ≤ n) (hs2 : 2 ≤ sRank) (F : Finset (ZMod n)) :
    ∀ (rides : List (ℕ × ℕ)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
      (hfit : RidesFit hs2 ff rides),
      RealizesFlowForest s.placed ff → ff.PortsDistinct → ff.GapsMatchPorts →
      FlowForestRideChain hn hs2 F s ff rides (ridesSteps hs2 ff rides hfit) := by
  intro rides
  induction rides with
  | nil => intro s ff hfit hR hD hM; exact ⟨rfl, hR⟩
  | cons e rest ih =>
      rcases e with ⟨i, f⟩
      intro s ff hfit hR hD hM
      have hi : i < sRank := hfit.choose
      have hf0 : 1 ≤ f := hfit.choose_spec.choose
      have hfn : f < n := hfit.choose_spec.choose_spec.choose
      have hf : f ≤ ff.gapAt i hi := hfit.choose_spec.choose_spec.choose_spec.choose
      have hrest := hfit.choose_spec.choose_spec.choose_spec.choose_spec
      have hR₁ := realizes_after_gapRide_uncond hn hs2 F s ff hR hD hM i f hi hf0 hfn hf
        (gapAt_lt_n ff hD i hi)
      have hD₁ := afterRide_portsDistinct ff i f hi hs2 hf hD hR hf0
      have hM₁ := afterRide_gapsMatchPorts ff i f hi hs2 hf hM
      refine ⟨hi, hf0, hfn, hf, hR, hR₁, _, rfl, ?_⟩
      exact ih _ _ hrest hR₁ hD₁ hM₁

theorem gapRideStepsValid_of_fit (hn : 2 ≤ n) (hs2 : 2 ≤ sRank) (F : Finset (ZMod n))
    (rides : List (ℕ × ℕ)) (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hfit : RidesFit hs2 ff rides)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts) :
    GapRideStepsValid F s (ridesSteps hs2 ff rides hfit) :=
  gapRideStepsValid_of_chain hn hs2 F s ff rides _
    (flowForestRideChain_of_fit hn hs2 F rides s ff hfit hR hD hM)

theorem ridesSteps_length (hs2 : 2 ≤ sRank) :
    ∀ (rides : List (ℕ × ℕ)) (ff : FlowForest n sRank) (h : RidesFit hs2 ff rides),
      (ridesSteps hs2 ff rides h).length = rides.length := by
  intro rides
  induction rides with
  | nil => intro ff h; rfl
  | cons e rest ih =>
      rcases e with ⟨i, f⟩
      intro ff h
      simp only [ridesSteps, List.length_cons, ih]

theorem ridesSteps_f_mem (hs2 : 2 ≤ sRank) :
    ∀ (rides : List (ℕ × ℕ)) (ff : FlowForest n sRank) (h : RidesFit hs2 ff rides),
      ∀ σ ∈ ridesSteps hs2 ff rides h, σ.f ∈ rides.map Prod.snd := by
  intro rides
  induction rides with
  | nil => intro ff h σ hσ; simp [ridesSteps] at hσ
  | cons e rest ih =>
      rcases e with ⟨i, f⟩
      intro ff h σ hσ
      simp only [ridesSteps, List.mem_cons] at hσ
      rcases hσ with rfl | hσ
      · simp [gapRideStepAtFF]
      · exact List.mem_cons_of_mem _ (ih _ _ σ hσ)


/-! ## fin_words residual flows ⇒ `RidesFit` -/

/-- Total gap accessor. -/
def FlowForest.gapD (ff : FlowForest n sRank) (j : ℕ) : ℕ := ff.gaps[j]?.getD 0

theorem FlowForest.gapAt_eq_gapD (ff : FlowForest n sRank) (j : ℕ) (hj : j < sRank) :
    ff.gapAt j hj = ff.gapD j := by
  have hjG : j < ff.gaps.length := by simpa [ff.hlenG] using hj
  simp [FlowForest.gapAt, FlowForest.gapD, List.getElem?_eq_getElem hjG]

/-- scheme.py `fin_words` ride list: edges `(b+m+1)%s` for `m = k .. k+cnt-1`,
positive flows only. -/
def finRides (s b : ℕ) (fl : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | k, cnt + 1 =>
      let e := (b + k + 1) % s
      if fl e = 0 then finRides s b fl (k + 1) cnt
      else (e, fl e) :: finRides s b fl (k + 1) cnt

theorem finRides_length_le (s b : ℕ) (fl : ℕ → ℕ) :
    ∀ cnt k, (finRides s b fl k cnt).length ≤ cnt := by
  intro cnt; induction cnt with
  | zero => intro k; simp [finRides]
  | succ c ih =>
      intro k; simp only [finRides]
      split_ifs
      · exact Nat.le_succ_of_le (ih _)
      · simpa using ih (k + 1)

theorem finRides_f_mem (s b : ℕ) (fl : ℕ → ℕ) :
    ∀ cnt k, ∀ e ∈ finRides s b fl k cnt, e.2 = fl e.1 ∧ (0 < s → e.1 < s) := by
  intro cnt; induction cnt with
  | zero => intro k e he; simp [finRides] at he
  | succ c ih =>
      intro k e he; simp only [finRides] at he
      split_ifs at he
      · exact ih _ e he
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl, fun h => Nat.mod_lt _ h⟩
        · exact ih _ e he

theorem add_mod_inj_of_lt {s b m m' : ℕ} (hm : m < s) (hm' : m' < s)
    (h : (b + m + 1) % s = (b + m' + 1) % s) : m = m' := by
  have h1 : (b + 1 + m) % s = (b + 1 + m') % s := by
    rw [show b + 1 + m = b + m + 1 by ring, show b + 1 + m' = b + m' + 1 by ring]; exact h
  have h2 : m % s = m' % s := Nat.ModEq.add_left_cancel' (b + 1) h1
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at h2

theorem succ_mod_add (s b k : ℕ) :
    ((b + k + 1) % s + 1) % s = (b + (k + 1) + 1) % s := by
  rw [Nat.add_mod ((b + k + 1) % s), Nat.mod_mod, ← Nat.add_mod]; ring_nf

/-- Gap invariant before the `k`-th scheme ride. -/
def FinInv (b : ℕ) (fl g : ℕ → ℕ) (k : ℕ) (ff : FlowForest n sRank) : Prop :=
  ∀ m, k ≤ m → m + 2 ≤ sRank →
    ff.gapD ((b + m + 1) % sRank) =
      g ((b + m + 1) % sRank) + (if m = k then fl ((b + m) % sRank) else 0)

theorem finRides_fit_aux (hs2 : 2 ≤ sRank) (b : ℕ) (fl g : ℕ → ℕ)
    (hfn : ∀ j, fl j < n)
    (hres : ∀ m, m + 2 ≤ sRank →
      fl ((b + m + 1) % sRank) ≤ g ((b + m + 1) % sRank) + fl ((b + m) % sRank)) :
    ∀ cnt k (ff : FlowForest n sRank), k + cnt + 1 ≤ sRank → FinInv b fl g k ff →
      RidesFit hs2 ff (finRides sRank b fl k cnt) := by
  intro cnt; induction cnt with
  | zero => intro k ff _ _; simp [finRides, RidesFit]
  | succ c ih =>
      intro k ff hkc hinv
      have hs0 : 0 < sRank := by omega
      have he : (b + k + 1) % sRank < sRank := Nat.mod_lt _ hs0
      have hgk := hinv k le_rfl (by omega)
      simp only [if_true] at hgk
      simp only [finRides]
      split_ifs with h0
      · apply ih (k + 1) ff (by omega)
        intro m hm hm2
        have := hinv m (by omega) hm2
        rw [this]
        by_cases hmk : m = k + 1
        · subst hmk; simp [show b + (k + 1) = b + k + 1 by ring, h0]
        · simp [hmk, show m ≠ k by omega]
      · refine ⟨he, by omega, hfn _, ?_, ?_⟩
        · rw [FlowForest.gapAt_eq_gapD, hgk]; exact hres k (by omega)
        · apply ih (k + 1) _ (by omega)
          intro m hm hm2
          have hmS : m + 1 < sRank := by omega
          have hne : (b + m + 1) % sRank ≠ (b + k + 1) % sRank := by
            intro h; have := add_mod_inj_of_lt (by omega) (by omega) h; omega
          have hm' : (b + m + 1) % sRank < sRank := Nat.mod_lt _ hs0
          by_cases hmk : m = k + 1
          · subst hmk
            have hsucc := succ_mod_add sRank b k
            have hg := afterRide_gap_grow ff _ (fl ((b + k + 1) % sRank)) he hs2
              (by rw [FlowForest.gapAt_eq_gapD, hgk]; exact hres k (by omega))
            rw [← FlowForest.gapAt_eq_gapD _ _ hm']
            simp only [hsucc] at hg
            rw [hg, FlowForest.gapAt_eq_gapD, hinv (k + 1) (by omega) hm2]
            simp [show b + (k + 1) = b + k + 1 by ring]
          · have hne2 : (b + m + 1) % sRank ≠ ((b + k + 1) % sRank + 1) % sRank := by
              rw [succ_mod_add]; intro h
              have := add_mod_inj_of_lt (by omega) (by omega) h; omega
            rw [← FlowForest.gapAt_eq_gapD _ _ hm', afterRide_gap_other _ _ _ he hs2 _ _ hm' hne hne2,
              FlowForest.gapAt_eq_gapD, hinv m (by omega) hm2]
            simp [hmk, show m ≠ k by omega]

/-- **fin_words fits**: zero-flow base `b`, residual capacity `f_e ≤ g_e + f_{e-1}`
along `b+1..b+s-1` ⇒ the scheme ride list fits the evolving gaps. -/
theorem finRides_fit (hs2 : 2 ≤ sRank) (ff : FlowForest n sRank) (b : ℕ) (fl : ℕ → ℕ)
    (hb : fl (b % sRank) = 0) (hfn : ∀ j, fl j < n)
    (hres : ∀ m, m + 2 ≤ sRank →
      fl ((b + m + 1) % sRank) ≤ ff.gapD ((b + m + 1) % sRank) + fl ((b + m) % sRank)) :
    RidesFit hs2 ff (finRides sRank b fl 0 (sRank - 1)) := by
  apply finRides_fit_aux hs2 b fl ff.gapD hfn hres (sRank - 1) 0 ff (by omega)
  intro m _ _
  by_cases hm : m = 0
  · subst hm; simp [hb]
  · simp [hm]

/-- Residual capacity from flow balance with nonnegative target gaps `g*`. -/
theorem finRides_fit_of_balance (hs2 : 2 ≤ sRank) (ff : FlowForest n sRank) (b : ℕ)
    (fl gStar : ℕ → ℕ) (hb : fl (b % sRank) = 0) (hfn : ∀ j, fl j < n)
    (hbal : ∀ m, m + 2 ≤ sRank →
      gStar ((b + m + 1) % sRank) + fl ((b + m + 1) % sRank) =
        ff.gapD ((b + m + 1) % sRank) + fl ((b + m) % sRank)) :
    RidesFit hs2 ff (finRides sRank b fl 0 (sRank - 1)) :=
  finRides_fit hs2 ff b fl hb hfn fun m hm =>
    residual_gap_ge_flow _ _ _ _ (hbal m hm)

/-- **fin_words ⇒ GapRideStepsValid** (unconditional Ready restore along the whole schedule). -/
theorem gapRideStepsValid_finRides (hn : 2 ≤ n) (hs2 : 2 ≤ sRank) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hR : RealizesFlowForest s.placed ff) (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts)
    (b : ℕ) (fl gStar : ℕ → ℕ) (hb : fl (b % sRank) = 0) (hfn : ∀ j, fl j < n)
    (hbal : ∀ m, m + 2 ≤ sRank →
      gStar ((b + m + 1) % sRank) + fl ((b + m + 1) % sRank) =
        ff.gapD ((b + m + 1) % sRank) + fl ((b + m) % sRank)) :
    ∃ steps : List (GapRideStep n),
      GapRideStepsValid F s steps ∧ steps.length ≤ sRank - 1 ∧
        ∀ σ ∈ steps, ∃ j < sRank, σ.f = fl j := by
  have hfit := finRides_fit_of_balance hs2 ff b fl gStar hb hfn hbal
  refine ⟨ridesSteps hs2 ff _ hfit, gapRideStepsValid_of_fit hn hs2 F _ s ff hfit hR hD hM, ?_, ?_⟩
  · rw [ridesSteps_length]; exact finRides_length_le _ _ _ _ _
  · intro σ hσ
    have h1 := ridesSteps_f_mem hs2 _ ff hfit σ hσ
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp h1
    obtain ⟨h2, h3⟩ := finRides_f_mem sRank b fl _ 0 e he
    exact ⟨e.1, h3 (by omega), hfe ▸ h2⟩


end FusionLogEn
