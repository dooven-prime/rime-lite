import FusionLogEn.FlowFinishSchedule

/-! # Forest layout (Lemma 2.1, s roots) + finish geometry (Lemma 3.1)

* Finish seeds: `openSlide_one`, `emptyRides_finish_budget`, `singleHole_openRideChain`.
* Forest merge accounting: `forestMerges`, `forestMerges_kU_le`, `covering_forest_merges_length`.
* Forest `LayoutChain`: `intervalForest_build`, `covering_forest_layoutChain`.
* Zero-flow cost: `covering_forest_layout_with_rot_le_twoM`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

/-! ## (1) Finish geometry -/

theorem openSlide_one (s : Placement n (Finset (ZMod n))) (B : Finset (ZMod n))
    (hn : 2 ≤ n) (h1 : s 1 = some B) (h0 : s 0 = none) :
    OpenSlideInv s B 1 := by
  refine ⟨by omega, by omega, h1, ?_, ?_⟩
  · have : (1 : ZMod n) - ((1 : ℕ) : ZMod n) = 0 := by simp
    simpa [this] using h0
  · intro i hi hik; omega

theorem emptyRides_finish_budget (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s ≤ n) (finalRot : ℕ) (hfin : finalRot ≤ n - 1) :
    FlowFinishBudget n s ⟨[], finalRot⟩ where
  hs := hs
  hsn := hsn
  hcard := by change (0 : ℕ) ≤ s - 1; omega
  hlegs := by intro r hr; cases hr
  hfin := hfin
  hpull := by simp [FlowFinishSchedule.dCount]

theorem openSlide_one_after_pWord (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (rot : ℕ)
    (h1 : (run F s (pWord rot)).placed 1 = some B)
    (h0 : (run F s (pWord rot)).placed 0 = none) :
    OpenSlideInv (run F s (pWord rot)).placed B 1 :=
  openSlide_one _ B hn h1 h0

theorem singleHole_openRideChain (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (rot : ℕ)
    (h1 : (run F s (pWord rot)).placed 1 = some B)
    (h0 : (run F s (pWord rot)).placed 0 = none) :
    OpenRideChain F s [⟨rot, 1, Nat.le_refl 1⟩] :=
  ⟨⟨B, openSlide_one_after_pWord hn F s B rot h1 h0⟩, trivial⟩

theorem rides_with_hypotheses_budget (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s ≤ n) (σ : FlowFinishSchedule n)
    (hcard : σ.rides.length ≤ s - 1)
    (hlegs : ∀ r ∈ σ.rides, FlowRide.LegOk (n := n) r)
    (hpull : σ.dCount ≤ (s - 1) * (n - s))
    (hfin : σ.finalRot ≤ n - 1) :
    FlowFinishBudget n s σ :=
  multiRide_budget n s hs hsn σ.rides σ.finalRot hcard hlegs
    (by simpa [FlowFinishSchedule.dCount] using hpull) hfin

/-! ## (2) Forest merges + Prop. 2.3 `k`-bounds -/

def forestMerges (packets : List (IntervalPacket n)) : List (IntervalMerge n) :=
  packets.flatMap fun p => p.tree.asMerges

theorem forestMerges_cons (p : IntervalPacket n) (rest : List (IntervalPacket n)) :
    forestMerges (p :: rest) = p.tree.asMerges ++ forestMerges rest := by
  simp [forestMerges, List.flatMap_cons]

private theorem merges_kU_le_append (msL msR : List (IntervalMerge n))
    (hL : ∀ i (hi : i < msL.length), msL[i].kU ≤ i + 1)
    (hR : ∀ i (hi : i < msR.length), msR[i].kU ≤ i + 1) :
    ∀ i (hi : i < (msL ++ msR).length), (msL ++ msR)[i].kU ≤ i + 1 := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases h1 : i < msL.length
  · have hget : (msL ++ msR)[i] = msL[i] := by
      rw [List.getElem_append_left h1]
    rw [hget]; exact hL i h1
  · have hle : msL.length ≤ i := by omega
    have hiR : i - msL.length < msR.length := by omega
    have hget : (msL ++ msR)[i] = msR[i - msL.length] := by
      rw [List.getElem_append_right (as := msL) (bs := msR) hle]
    rw [hget]
    exact Nat.le_trans (hR _ hiR) (by omega)

theorem forestMerges_kU_le :
    ∀ (packets : List (IntervalPacket n)),
      ∀ i (hi : i < (forestMerges packets).length),
        (forestMerges packets)[i].kU ≤ i + 1
  | [], _, hi => by simp [forestMerges] at hi
  | p :: rest, i, hi => by
      have hi' : i < (p.tree.asMerges ++ forestMerges rest).length := by
        rwa [← forestMerges_cons p rest]
      have h := merges_kU_le_append p.tree.asMerges (forestMerges rest)
        (fun j hj => p.tree.asMerges_kU_le j hj)
        (fun j hj => forestMerges_kU_le rest j hj) i hi'
      simpa [forestMerges_cons] using h

theorem forestMerges_length_eq_sum (packets : List (IntervalPacket n)) :
    (forestMerges packets).length =
      (packets.map (fun p => p.tree.asMerges.length)).sum := by
  induction packets with
  | nil => simp [forestMerges]
  | cons p rest ih =>
      rw [forestMerges_cons]
      simp only [List.map_cons, List.length_append, List.sum_cons, ih]

theorem covering_forest_merges_length (packets : List (IntervalPacket n)) (s : ℕ)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n) :
    (forestMerges packets).length = n - s := by
  rw [forestMerges_length_eq_sum,
    covering_forest_trees_merge_count (n := n) packets s hlen hsum]

/-! ## (3) Forest LayoutChain -/

def PacketSupportsDisjoint (packets : List (IntervalPacket n)) : Prop :=
  ∀ i j : ℕ, (hi : i < packets.length) → (hj : j < packets.length) → i ≠ j →
    Disjoint packets[i].support packets[j].support

def SeedAtomsFor (s : Placement n (Finset (ZMod n))) (origin : ZMod n)
    (packets : List (IntervalPacket n)) : Prop :=
  ∀ p ∈ packets, ∀ x ∈ p.support,
    s (x - origin) = some (cyclicInterval x 1)

private theorem mem_rest_getElem {α : Type*} (p : α) {rest : List α} {q : α}
    (hq : q ∈ rest) :
    ∃ j : ℕ, ∃ hj : j + 1 < (p :: rest).length, (p :: rest)[j + 1] = q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  exact ⟨j, by simp [List.length_cons]; omega, by simp [List.getElem_cons_succ]⟩

theorem intervalForest_build (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ (packets : List (IntervalPacket n)) (s : Execution n (ZMod n)) (origin : ZMod n),
      StrongParked s.placed origin →
      s.placed 0 ≠ none →
      SeedAtomsFor s.placed origin packets →
      PacketSupportsDisjoint packets →
      LayoutChain F s origin (forestMerges packets) ∧
        StrongParked
          (run F s (layoutChainWord origin (forestMerges packets))).placed
          (mergesFinalOrigin origin (forestMerges packets)) ∧
        (run F s (layoutChainWord origin (forestMerges packets))).placed 0 ≠ none ∧
        (∀ (x : ZMod n) (B : Finset (ZMod n)),
          (∀ p ∈ packets, x ∉ p.support) →
          s.placed (x - origin) = some B →
          (run F s (layoutChainWord origin (forestMerges packets))).placed
            (x - mergesFinalOrigin origin (forestMerges packets)) = some B)
  | [], s, origin, hS, h0, _, _ => by
      have hfm : forestMerges ([] : List (IntervalPacket n)) = [] := by simp [forestMerges]
      rw [hfm]
      refine ⟨LayoutChain.nil hS h0, ?_, ?_, ?_⟩
      · simpa [layoutChainWord, mergesFinalOrigin, run] using hS
      · simpa [layoutChainWord, run] using h0
      · intro x B _ hsel
        simpa [layoutChainWord, mergesFinalOrigin, run] using hsel
  | p :: rest, s, origin, hS, h0, hatoms, hdisj => by
      have hatomsP : ∀ x ∈ cyclicInterval p.a p.k,
          s.placed (x - origin) = some (cyclicInterval x 1) := by
        intro x hx
        exact hatoms p (List.Mem.head _) x (by simpa [IntervalPacket.support] using hx)
      obtain ⟨hchainP, hSP, _hAtP, hforeignP⟩ :=
        intervalTree_build hn F p.tree s origin hS h0 hatomsP
      set sP := run F s (layoutChainWord origin p.tree.asMerges)
      set originP := mergesFinalOrigin origin p.tree.asMerges
      have h0P : sP.placed 0 ≠ none := (LayoutChain.final_strongParked F hchainP).2
      have hatomsRest : SeedAtomsFor sP.placed originP rest := by
        intro q hq x hx
        obtain ⟨j, hj, hjq⟩ := mem_rest_getElem p hq
        have hd : Disjoint (p :: rest)[0].support (p :: rest)[j + 1].support :=
          hdisj 0 (j + 1) (by simp) hj (by omega)
        simp only [List.getElem_cons_zero, hjq] at hd
        have hxP : x ∉ cyclicInterval p.a p.k := by
          have : x ∉ p.support := Finset.disjoint_right.mp hd hx
          simpa [IntervalPacket.support] using this
        exact hforeignP x (cyclicInterval x 1) hxP
          (hatoms q (List.Mem.tail _ hq) x hx)
      have hdisjRest : PacketSupportsDisjoint rest := by
        intro i j hi hj hne
        exact hdisj (i + 1) (j + 1)
          (by simp [List.length_cons]; omega)
          (by simp [List.length_cons]; omega) (by omega)
      obtain ⟨hchainR, hSR, h0R, hforeignR⟩ :=
        intervalForest_build hn F rest sP originP hSP h0P hatomsRest hdisjRest
      have hfm := forestMerges_cons p rest
      have happend :
          LayoutChain F s origin (p.tree.asMerges ++ forestMerges rest) :=
        LayoutChain.append F hchainP (by simpa [sP, originP] using hchainR)
      rw [hfm]
      refine ⟨happend, ?_, ?_, ?_⟩
      · have hword := run_layoutChainWord_append F s origin p.tree.asMerges
          (forestMerges rest)
        have horig := mergesFinalOrigin_append origin p.tree.asMerges
          (forestMerges rest)
        simpa [hword, horig, sP, originP] using hSR
      · have hword := run_layoutChainWord_append F s origin p.tree.asMerges
          (forestMerges rest)
        simpa [hword, sP, originP] using h0R
      · intro x B hxAll hsel
        have hxP : x ∉ cyclicInterval p.a p.k := by
          have : x ∉ p.support := hxAll p (List.Mem.head _)
          simpa [IntervalPacket.support] using this
        have hmid := hforeignP x B hxP hsel
        have hxRest : ∀ q ∈ rest, x ∉ q.support := fun q hq =>
          hxAll q (List.Mem.tail _ hq)
        have hword := run_layoutChainWord_append F s origin p.tree.asMerges
          (forestMerges rest)
        have horig := mergesFinalOrigin_append origin p.tree.asMerges
          (forestMerges rest)
        simpa [hword, horig, sP, originP] using hforeignR x B hxRest hmid

theorem seed_atoms_for_any (packets : List (IntervalPacket n)) :
    SeedAtomsFor (singletonExecution n).placed 0 packets := by
  intro p _ x _; exact seed_all_atoms x

theorem covering_forest_layoutChain (hn : 2 ≤ n) (F : Finset (ZMod n))
    (packets : List (IntervalPacket n)) (s : ℕ)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets) :
    LayoutChain F (singletonExecution n) 0 (forestMerges packets) ∧
      (forestMerges packets).length = n - s ∧
      (∀ i < n - s,
        layoutChainKs (0 : ZMod n) (forestMerges packets) i ≤ i + 1) := by
  have h0occ : (singletonExecution n).placed 0 ≠ none := by
    have h := singleton_seed_at (n := n) (0 : ZMod n)
    intro hnone; simp [hnone] at h
  obtain ⟨hchain, _, _, _⟩ :=
    intervalForest_build hn F packets (singletonExecution n) 0
      seed_strongParked h0occ (seed_atoms_for_any packets) hdisj
  refine ⟨hchain, covering_forest_merges_length packets s hlen hsum, ?_⟩
  intro i hi
  have hi' : i < (forestMerges packets).length := by
    rwa [covering_forest_merges_length packets s hlen hsum]
  rw [layoutChainKs_get (0 : ZMod n) (forestMerges packets) i hi']
  exact forestMerges_kU_le packets i hi'

/-- The canonical covering-forest fusion phase preserves an occupied packet
at site zero, providing the cursor anchor required by the flow-finish budget. -/
theorem covering_forest_layoutChain_zero_anchor (hn : 2 ≤ n) (F : Finset (ZMod n))
    (packets : List (IntervalPacket n)) (s : ℕ)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets) :
    (run F (singletonExecution n) (layoutChainWord (0 : ZMod n)
      (forestMerges packets))).placed 0 ≠ none := by
  obtain ⟨hchain, _, _⟩ :=
    covering_forest_layoutChain hn F packets s hlen hsum hdisj
  exact (LayoutChain.final_strongParked F hchain).2

/-- Layout + rotation-only finish ≤ `M(s)` for a covering forest (zero-flow subclass). -/
theorem covering_forest_layout_with_rot_le_twoM (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (packets : List (IntervalPacket n)) (s : ℕ) (e : ZMod n)
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n)
    (hdisj : PacketSupportsDisjoint packets)
    (hfirst :
      rotToPort1 (layoutChainVs (0 : ZMod n) (forestMerges packets) 0) +
        layoutChainKs (0 : ZMod n) (forestMerges packets) 0 - 1 ≤ n - 1) :
    2 * ((layoutChainWord (0 : ZMod n) (forestMerges packets)).length + e.val) ≤
      twoM n s := by
  have hn2 : 2 ≤ n := by omega
  set ms := forestMerges packets
  obtain ⟨hchain, hlenMs, hk⟩ :=
    covering_forest_layoutChain hn2 (allRSelectedPair n) packets s hlen hsum hdisj
  have hbud := emptyRides_finish_budget n s hs (by omega) e.val
    (Nat.le_sub_one_of_lt (ZMod.val_lt e))
  set σ : FlowFinishSchedule n := ⟨[], e.val⟩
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
  have h0leg : legs' 0 ≤ n - 1 := hfirst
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
  have hσlen : σ.word.length = e.val := by
    simp [σ, FlowFinishSchedule.word, pWord_length]
  rw [hwordSum]
  simpa [hσlen] using harith

end FusionLogEn
