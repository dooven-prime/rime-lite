import FusionLogEn.PacketExtract

/-! # Gap-flow finish plans (scheme.py `fin_words` / Prop. 3.3)

Normalized hole flows between a parked covering forest and a target gap vector,
then the corresponding `OpenRideSpec` list (mirror of `numerics/ub/scheme.py`).

* `parkedGap` / `parkedGaps`: gap after each packet (`k − 1`).
* `NormalizedFlows`: flow vector with a zero entry and capacity `f ≤ n−s`.
* `GapFlowPlan`: ride specs + final rotation from a zero-flow base.
* Budget: ≤ `s−1` rides, each `f ≤ n−s` ⇒ Lemma 3.1 pull bound.
* Empty rides ⇒ `OpenRideSpecsValid` (rotation-only / zero-flow).
* Nontrivial plans discharge `OpenRideSpecsValid` via `GapFlowCorridors`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

/-! ## Gaps -/

/-- Parked covering gap after a packet of size `k`: `k - 1` empty ports to the next root. -/
def parkedGap (k : ℕ) : ℕ := k - 1

theorem parkedGap_succ {k : ℕ} (hk : 1 ≤ k) : parkedGap k + 1 = k := by
  simp [parkedGap]; omega

/-- Parked gaps of a covering packet list. -/
def parkedGaps (packets : List (IntervalPacket n)) : List ℕ :=
  packets.map (fun p => parkedGap p.k)

theorem parkedGaps_length (packets : List (IntervalPacket n)) :
    (parkedGaps packets).length = packets.length := by
  simp [parkedGaps]

private theorem sum_map_pred_add_length (packets : List (IntervalPacket n))
    (hk : ∀ p ∈ packets, 1 ≤ p.k) :
    (packets.map (fun p => p.k - 1)).sum + packets.length =
      (packets.map (fun p => p.k)).sum := by
  induction packets with
  | nil => simp
  | cons p rest ih =>
      have hp : 1 ≤ p.k := hk p (List.Mem.head _)
      have hr := ih (fun q hq => hk q (List.Mem.tail _ hq))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Σ parked gaps = `n − s` for a covering forest of `s` packets. -/
theorem parkedGaps_sum_of_covering (packets : List (IntervalPacket n)) (sRank : ℕ)
    (hlen : packets.length = sRank)
    (hsum : (packets.map (fun p => p.k)).sum = n) :
    (parkedGaps packets).sum = n - sRank := by
  have hk : ∀ p ∈ packets, 1 ≤ p.k := fun p _ => Nat.succ_le_of_lt p.hk0
  have hEq := sum_map_pred_add_length packets hk
  have : (parkedGaps packets).sum + sRank = n := by
    simpa [parkedGaps, parkedGap, hlen, hsum] using hEq
  omega

/-! ## Normalized flows -/

/-- A normalized flow vector with the Prop. 3.3 capacity bounds. -/
structure NormalizedFlows (n s : ℕ) where
  flows : List ℕ
  hlen : flows.length = s
  hzero : ∃ i < s, flows[i]?.getD 0 = 0
  hcap : ∀ f ∈ flows, f ≤ n - s

/-- Positive-flow indices after a zero-flow base `b`, in scheme order `b+1..b+s-1`. -/
def positiveRideIndices (flows : List ℕ) (b : ℕ) : List ℕ :=
  let s := flows.length
  (List.range (s - 1)).filterMap fun k =>
    let i := (b + k + 1) % s
    if flows[i]?.getD 0 = 0 then none else some i

theorem positiveRideIndices_length_le (flows : List ℕ) (b : ℕ) :
    (positiveRideIndices flows b).length ≤ flows.length - 1 := by
  simp only [positiveRideIndices]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp [List.length_range])

/-- Build an `OpenRideSpec` when `1 ≤ f < n`. -/
def mkRideSpec (rot f : ℕ) (B : Finset (ZMod n)) (h0 : 1 ≤ f) (hfn : f < n) :
    OpenRideSpec n :=
  ⟨rot, f, h0, hfn, B⟩

/-- Ride specs aligned with `indices` / `rots` / per-index flow values `fs`. -/
def openRideSpecsFrom
    (fs : List ℕ) (Bs : List (Finset (ZMod n))) (rots : List ℕ) :
    List (OpenRideSpec n) :=
  (fs.zip (Bs.zip rots)).filterMap fun t =>
    let f := t.1
    let B := t.2.1
    let rot := t.2.2
    if h0 : 1 ≤ f then
      if hfn : f < n then some (mkRideSpec rot f B h0 hfn) else none
    else none

theorem openRideSpecsFrom_length_le
    (fs : List ℕ) (Bs : List (Finset (ZMod n))) (rots : List ℕ) :
    (openRideSpecsFrom (n := n) fs Bs rots).length ≤ fs.length := by
  simp only [openRideSpecsFrom]
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  rw [List.length_zip]
  exact Nat.min_le_left _ _

theorem openRideSpecsFrom_f_mem
    (fs : List ℕ) (Bs : List (Finset (ZMod n))) (rots : List ℕ) :
    ∀ σ ∈ openRideSpecsFrom (n := n) fs Bs rots, σ.f ∈ fs := by
  intro σ hσ
  simp only [openRideSpecsFrom, List.mem_filterMap] at hσ
  obtain ⟨⟨f, Brot⟩, ht, h⟩ := hσ
  have hf : f ∈ fs := (List.of_mem_zip ht).1
  rcases Brot with ⟨B, rot⟩
  by_cases h0 : 1 ≤ f
  · by_cases hfn : f < n
    · simp [dif_pos h0, dif_pos hfn] at h
      cases h; exact hf
    · simp [dif_pos h0, dif_neg hfn] at h
  · simp [dif_neg h0] at h

theorem openRideSpecsFrom_f_le (φ : NormalizedFlows n s)
    (fs : List ℕ) (Bs : List (Finset (ZMod n))) (rots : List ℕ)
    (hfs : ∀ f ∈ fs, f ∈ φ.flows) :
    ∀ σ ∈ openRideSpecsFrom (n := n) fs Bs rots, σ.f ≤ n - s := by
  intro σ hσ
  exact φ.hcap σ.f (hfs _ (openRideSpecsFrom_f_mem fs Bs rots σ hσ))

/-! ## Gap-flow plan -/

/-- Full gap-flow finish plan (scheme.py `fin_words` one base).

`fs` / `Bs` / `rots` are the positive-flow ride data in scheme order
(length ≤ `s − 1`, each `f` drawn from `flows`). -/
structure GapFlowPlan (n s : ℕ) [NeZero n] where
  flows : NormalizedFlows n s
  packets : List (IntervalPacket n)
  hpack : packets.length = s
  base : ℕ
  hbase : base < s
  hbase0 : flows.flows[base]?.getD 0 = 0
  fs : List ℕ
  Bs : List (Finset (ZMod n))
  rots : List ℕ
  finalRot : ℕ
  hfin : finalRot ≤ n - 1
  hfs_len : fs.length ≤ s - 1
  hBs_len : Bs.length = fs.length
  hrots_len : rots.length = fs.length
  hfs_mem : ∀ f ∈ fs, f ∈ flows.flows
  hfs_pos : ∀ f ∈ fs, 1 ≤ f
  hlegs : ∀ σ ∈ openRideSpecsFrom (n := n) fs Bs rots,
    OpenRideSpec.LegOk (n := n) σ

def GapFlowPlan.specs (π : GapFlowPlan n s) : List (OpenRideSpec n) :=
  openRideSpecsFrom (n := n) π.fs π.Bs π.rots

def GapFlowPlan.schedule (π : GapFlowPlan n s) : FlowFinishSchedule n :=
  ⟨π.specs.map OpenRideSpec.toRide, π.finalRot⟩

theorem GapFlowPlan.specs_length_le (π : GapFlowPlan n s) :
    π.specs.length ≤ s - 1 :=
  Nat.le_trans (openRideSpecsFrom_length_le (n := n) π.fs π.Bs π.rots) π.hfs_len

theorem GapFlowPlan.budget (π : GapFlowPlan n s) (hs : 1 ≤ s) (hsn : s ≤ n) :
    FlowFinishBudget n s π.schedule := by
  refine finishSchedule_of_specs_budget n s hs hsn π.specs π.finalRot
    π.specs_length_le π.hlegs ?_ π.hfin
  intro σ hσ
  exact openRideSpecsFrom_f_le π.flows π.fs π.Bs π.rots π.hfs_mem σ hσ

/-- Sequential corridor witnesses for a plan (discharges `OpenRideSpecsValid`). -/
def GapFlowCorridors (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) :
    List (OpenRideSpec n) → Prop :=
  OpenRideSpecsValid F s₀

theorem GapFlowPlan.valid_of_corridors (π : GapFlowPlan n s)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n))
    (h : GapFlowCorridors F s₀ π.specs) :
    OpenRideSpecsValid F s₀ π.specs :=
  h

/-- Zero-flow / rotation-only: empty rides, always corridor-valid. -/
theorem openRideSpecsValid_nil (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) :
    OpenRideSpecsValid F s₀ [] :=
  trivial

theorem openRideSpecsFrom_nil :
    openRideSpecsFrom (n := n) ([] : List ℕ) [] [] = [] := by
  simp [openRideSpecsFrom]

/-- Package: corridors ⇒ fusion-free FIN meeting Lemma 3.1. -/
theorem finish_of_gapFlowPlan (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s₀ : Execution n (ZMod n)) (π : GapFlowPlan n s)
    (hs : 1 ≤ s) (hsn : s ≤ n)
    (hcor : GapFlowCorridors F s₀ π.specs) :
    OpenRideChain F s₀ π.schedule.rides ∧
      FlowFinishBudget n s π.schedule ∧
      completeFusionLog F s₀ π.schedule.word = [] := by
  obtain ⟨hchain, hbud, hfree⟩ :=
    finish_of_openRideSpecs hn F s₀ s hs hsn π.specs π.finalRot
      hcor π.specs_length_le π.hlegs
      (fun σ hσ => openRideSpecsFrom_f_le π.flows π.fs π.Bs π.rots π.hfs_mem σ hσ)
      π.hfin
  exact ⟨hchain, hbud, hfree⟩

/-- All-zero flow vector of length `s ≥ 1`. -/
def zeroNormalizedFlows (s : ℕ) (hs : 1 ≤ s) (_hsn : s ≤ n) : NormalizedFlows n s where
  flows := List.replicate s 0
  hlen := by simp
  hzero := ⟨0, by omega, by
    have hlt : 0 < (List.replicate s (0 : ℕ)).length := by simp; omega
    simp [List.getElem?_eq_getElem hlt, List.getElem_replicate hlt]⟩
  hcap := by
    intro f hf
    have hf' : ¬s = 0 ∧ f = 0 := by simpa [List.mem_replicate] using hf
    exact hf'.2 ▸ Nat.zero_le _

/-- Rotation-only plan: empty rides. -/
def rotOnlyPlan (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s ≤ n) (hlen : packets.length = s)
    (finalRot : ℕ) (hfin : finalRot ≤ n - 1) : GapFlowPlan n s where
  flows := zeroNormalizedFlows (n := n) s hs hsn
  packets := packets
  hpack := hlen
  base := 0
  hbase := by omega
  hbase0 := by
    dsimp [zeroNormalizedFlows]
    have hlt : 0 < (List.replicate s (0 : ℕ)).length := by simp; omega
    simp [List.getElem?_eq_getElem hlt, List.getElem_replicate hlt]
  fs := []
  Bs := []
  rots := []
  finalRot := finalRot
  hfin := hfin
  hfs_len := Nat.zero_le _
  hBs_len := rfl
  hrots_len := rfl
  hfs_mem := by intro f hf; cases hf
  hfs_pos := by intro f hf; cases hf
  hlegs := by intro σ hσ; simp [openRideSpecsFrom_nil] at hσ

theorem rotOnlyPlan_specs_nil (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s ≤ n) (hlen : packets.length = s)
    (finalRot : ℕ) (hfin : finalRot ≤ n - 1) :
    (rotOnlyPlan packets s hs hsn hlen finalRot hfin).specs = [] := by
  simp [GapFlowPlan.specs, rotOnlyPlan, openRideSpecsFrom_nil]

theorem rotOnlyPlan_corridors (packets : List (IntervalPacket n)) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s ≤ n) (hlen : packets.length = s)
    (finalRot : ℕ) (hfin : finalRot ≤ n - 1)
    (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) :
    GapFlowCorridors F s₀ (rotOnlyPlan packets s hs hsn hlen finalRot hfin).specs := by
  rw [rotOnlyPlan_specs_nil]
  exact openRideSpecsValid_nil F s₀

/-- Flows collected at positive ride indices (scheme order). -/
def flowsAtIndices (flows : List ℕ) (indices : List ℕ) : List ℕ :=
  indices.map fun i => flows[i]?.getD 0

theorem flowsAtIndices_mem (flows : List ℕ) (indices : List ℕ)
    (hbound : ∀ i ∈ indices, i < flows.length) :
    ∀ f ∈ flowsAtIndices flows indices, f ∈ flows := by
  intro f hf
  simp only [flowsAtIndices, List.mem_map] at hf
  obtain ⟨i, hi, rfl⟩ := hf
  have hlt := hbound i hi
  have : flows[i]?.getD 0 = flows[i] := by
    simp [List.getElem?_eq_getElem hlt]
  rw [this]
  exact List.getElem_mem hlt

end FusionLogEn
