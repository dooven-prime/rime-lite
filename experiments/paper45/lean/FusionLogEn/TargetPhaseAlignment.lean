import FusionLogEn.NormalizedFlowExistence
import FusionLogEn.RidePortAccounting

/-! # Literal endpoint recovery from the normalized gap rides -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n sRank : ℕ} [NeZero n]

/-- Equal gaps in a common packet indexing determine all relative ports.
An absolute port for one named packet fixes the remaining phase. -/
theorem ports_eq_of_gaps_eq_of_anchor_eq
    (source target : FlowForest n sRank)
    (hsource : source.GapsMatchPorts) (htarget : target.GapsMatchPorts)
    (gaps : source.gaps = target.gaps) (phase : ZMod n)
    (j : ℕ) (hj : j < sRank)
    (anchor : source.portAt j hj + phase = target.portAt j hj) :
    ∀ i (hi : i < sRank), source.portAt i hi + phase = target.portAt i hi := by
  have cum (k : ℕ) (hk : k < sRank) : cumGap source k = cumGap target k := by
    rw [cumGap_take source k (by omega), cumGap_take target k (by omega), gaps]
  have hzero : source.portAt 0 source.hs + phase = target.portAt 0 target.hs := by
    rw [port_eq_cum source hsource source.hs j hj,
      port_eq_cum target htarget target.hs j hj, cum j hj] at anchor
    exact add_right_cancel (by simpa only [add_right_comm] using anchor)
  intro i hi
  rw [port_eq_cum source hsource source.hs i hi,
    port_eq_cum target htarget target.hs i hi, cum i hi, add_right_comm, hzero]

private theorem flowForest_site (ff : FlowForest n sRank)
    (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts) (q : ZMod n) :
    ∃ i, ∃ hi : i < sRank, ∃ j ≤ ff.gapAt i hi,
      q = ff.portAt i hi + (j : ZMod n) := by
  let x := (q - ff.portAt 0 ff.hs).val
  have hfull : x < cumGap ff sRank := by
    rw [cumGap_sRank ff hD]
    exact ZMod.val_lt _
  have findGap : ∀ k ≤ sRank, x < cumGap ff k →
      ∃ i, ∃ hi : i < sRank, ∃ j ≤ ff.gapAt i hi, x = cumGap ff i + j := by
    intro k
    induction k with
    | zero => simp [cumGap]
    | succ k ih =>
        intro hk hx
        have hlt : k < sRank := by omega
        by_cases h : x < cumGap ff k
        · exact ih (by omega) h
        · rw [cumGap_succ ff k hlt] at hx
          exact ⟨k, hlt, x - cumGap ff k, by omega, by omega⟩
  obtain ⟨i, hi, j, hj, hx⟩ := findGap sRank le_rfl hfull
  refine ⟨i, hi, j, hj, ?_⟩
  have hc : (x : ZMod n) = q - ff.portAt 0 ff.hs := ZMod.natCast_zmod_val _
  rw [hx, Nat.cast_add] at hc
  rw [port_eq_cum ff hM ff.hs i hi]
  linear_combination -hc

/-- Named roots and their gaps determine the literal placement, including its
empty sites. -/
theorem rotate_eq_of_flowForests
    {P T : Placement n (Finset (ZMod n))}
    (source target : FlowForest n sRank)
    (hR : RealizesFlowForest P source) (hT : RealizesFlowForest T target)
    (targetDistinct : target.PortsDistinct)
    (sourceMatch : source.GapsMatchPorts) (targetMatch : target.GapsMatchPorts)
    (names : source.SameNamedPackets target) (gaps : source.gaps = target.gaps)
    (phase : ZMod n)
    (ports : ∀ i (hi : i < sRank), source.portAt i hi + phase = target.portAt i hi) :
    rotate phase P = T := by
  funext q
  obtain ⟨i, hi, j, hj, rfl⟩ := flowForest_site target targetDistinct targetMatch q
  have atSource : target.portAt i hi + (j : ZMod n) - phase =
      source.portAt i hi + (j : ZMod n) := by rw [← ports i hi]; abel
  simp only [rotate, atSource]
  cases j with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hs : source.startAt i hi = target.startAt i hi := by
        simp only [FlowForest.startAt]; congr 1; exact names.2
      have hk : source.sizeAt i hi = target.sizeAt i hi := by
        simp only [FlowForest.sizeAt]; congr 1; exact names.1
      rw [hR.1 i hi, hT.1 i hi, hs, hk]
  | succ k =>
      have hg : source.gapAt i hi = target.gapAt i hi := by
        simp only [FlowForest.gapAt]; congr 1
      rw [← emptyBehind_site_of_match source sourceMatch i hi k,
        ← emptyBehind_site_of_match target targetMatch i hi k,
        hR.2 i hi k (by omega), hT.2 i hi k (by omega)]

private theorem gaps_eq_of_balanced_ports
    (source mid target : FlowForest n sRank)
    (sourceMatch : source.GapsMatchPorts)
    (midDistinct : mid.PortsDistinct) (midMatch : mid.GapsMatchPorts)
    (targetDistinct : target.PortsDistinct) (targetMatch : target.GapsMatchPorts)
    (flow : ℕ → ℕ) (rotations : ℕ)
    (balance : ∀ i (_ : i < sRank), let j := (i + 1) % sRank
      target.gapD j + flow j = source.gapD j + flow i)
    (ports : ∀ i (hi : i < sRank), let j := (i + 1) % sRank
      mid.portAt j (mid.succ_lt i hi) = source.portAt j (source.succ_lt i hi) +
        (rotations : ZMod n) - (flow i : ZMod n)) :
    mid.gaps = target.gaps := by
  apply List.ext_getElem (mid.hlenG.trans target.hlenG.symm)
  intro i hi _
  have hlt : i < sRank := mid.hlenG ▸ hi
  obtain ⟨k, hk, hki⟩ := succ_mod_surjective_below mid.hs i hlt
  have hp := ports k hk
  dsimp only at hp
  have hpi : mid.portAt i hlt = source.portAt i hlt +
      (rotations : ZMod n) - (flow k : ZMod n) := by
    simpa only [hki] using hp
  have hsuc := ports i hlt
  have hsrc := sourceMatch i hlt
  have hmid := midMatch i hlt
  have htar := targetMatch i hlt
  dsimp only at hsuc hsrc hmid htar
  have hb := balance k hk
  dsimp only at hb
  rw [hki, ← target.gapAt_eq_gapD i hlt, ← source.gapAt_eq_gapD i hlt] at hb
  have hcast := congrArg (fun t : ℕ => (t : ZMod n)) hb
  push_cast at hcast hsrc hmid htar
  rw [hsuc, hpi, hsrc] at hmid
  have heq : (mid.gapAt i hlt : ZMod n) = (target.gapAt i hlt : ZMod n) := by
    linear_combination -hmid - hcast
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (gapAt_lt_n mid midDistinct i hlt),
    ZMod.val_natCast_of_lt (gapAt_lt_n target targetDistinct i hlt)] at hval
  exact hval

/-- Equal-gap placements require only the relative phase rotation. This
handles both a single packet and a fully occupied terminal placement. -/
theorem FlowTarget.finish_of_equal_gaps (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (source : FlowForest n sRank) (target : FlowTarget n sRank)
    (hR : RealizesFlowForest s.placed source) (hM : source.GapsMatchPorts)
    (names : source.SameNamedPackets target.forest) (gaps : source.gaps = target.forest.gaps) :
    ∃ σ : FlowFinishSchedule n,
      (run F s σ.word).placed = target.placement ∧
      completeFusionLog F s σ.word = [] ∧
      FlowFinishBudget n sRank σ ∧ σ.word.length ≤ n - 1 ∧ σ.rides = [] := by
  let phase := target.phase 0 source.hs - source.portAt 0 source.hs
  let σ : FlowFinishSchedule n := ⟨[], phase.val⟩
  have phaseBound : phase.val ≤ n - 1 := by have := ZMod.val_lt phase; omega
  have phaseAtAnchor : source.portAt 0 source.hs + phase = target.phase 0 source.hs := by
    dsimp [phase]; abel
  have ports := ports_eq_of_gaps_eq_of_anchor_eq source target.forest hM
    target.gapsMatchPorts gaps phase 0 source.hs phaseAtAnchor
  have word : σ.word = pWord phase.val := by simp [σ, FlowFinishSchedule.word]
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [word, run_rotation]
    exact rotate_eq_of_flowForests source target.forest hR target.realizes
      target.portsDistinct hM target.gapsMatchPorts names gaps phase ports
  · rw [word]
    simpa only [pWord_eq_replicate] using completeFusionLog_pWord F s phase.val
  · exact ⟨source.hs, portsDistinct_card_le target.forest target.portsDistinct,
      Nat.zero_le _, by simp [σ], phaseBound, Nat.zero_le _⟩
  · exact ⟨by rw [word, pWord_length]; exact phaseBound, rfl⟩

/-- Starting at the occupied-zero replay boundary, the actual open rides and
one final rotation realize the literal target and satisfy the finish budget.
The packet following the zero-flow edge determines the final rotation. -/
theorem FlowTarget.finish_of_zero_occupied (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (source : FlowForest n sRank)
    (target : FlowTarget n sRank) (names : source.SameNamedPackets target.forest)
    (hR : RealizesFlowForest s.placed source) (hD : source.PortsDistinct)
    (hM : source.GapsMatchPorts) (hzero : s.placed 0 ≠ none) :
    ∃ σ : FlowFinishSchedule n,
      (run F s σ.word).placed = target.placement ∧
      completeFusionLog F s σ.word = [] ∧
      FlowFinishBudget n sRank σ ∧
      (∀ r ∈ σ.rides, r.f ≤ n - sRank) := by
  obtain ⟨flow, cut, hcut, hbalance, balance⟩ := target.exists_normalizedFlows source
  have flowLt (i : ℕ) : flow.flowD i < n := by have := flow.flowD_le i; omega
  let rides := finRides sRank cut flow.flowD 0 (sRank - 1)
  have fit : RidesFit hs2 source rides :=
    finRides_fit_of_balance hs2 source cut flow.flowD target.targetGap
      hbalance.1 flowLt hbalance.2
  let steps := ridesSteps hs2 source rides fit
  have valid : GapRideStepsValid F s steps :=
    gapRideStepsValid_of_fit hn hs2 F rides s source fit hR hD hM
  obtain ⟨mid, realized, distinct, gapMatch, sizes, starts, portDisplacement⟩ :=
    ridesSteps_endpoint hn hs2 F rides s source fit hR hD hM
  have ports (i : ℕ) (hi : i < sRank) :
      mid.portAt ((i + 1) % sRank) (mid.succ_lt i hi) =
        source.portAt ((i + 1) % sRank) (source.succ_lt i hi) +
          (rideRotations steps : ZMod n) - (flow.flowD i : ZMod n) := by
    have h := portDisplacement _ (source.succ_lt i hi)
    rw [finRides_displacement source.hs cut flow.flowD hbalance.1 i hi] at h
    exact h
  have gaps := gaps_eq_of_balanced_ports source mid target.forest hM distinct gapMatch
    target.portsDistinct target.gapsMatchPorts flow.flowD (rideRotations steps) balance ports
  let j := (cut + 1) % sRank
  have hj : j < sRank := source.succ_lt cut hcut
  let phase := target.phase j hj - source.portAt j hj - (rideRotations steps : ZMod n)
  have hphase : mid.portAt j hj + phase = target.phase j hj := by
    have hz : flow.flowD cut = 0 := by simpa only [Nat.mod_eq_of_lt hcut] using hbalance.1
    have hp := ports cut hcut
    rw [hz, Nat.cast_zero, sub_zero] at hp
    dsimp only [phase, j]
    rw [hp]
    abel
  have same : mid.SameNamedPackets target.forest :=
    ⟨sizes.trans names.1, starts.trans names.2⟩
  have aligned := ports_eq_of_gaps_eq_of_anchor_eq mid target.forest gapMatch
    target.gapsMatchPorts gaps phase j hj hphase
  let specs := steps.map GapRideStep.toSpec
  let σ : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, phase.val⟩
  have word : σ.word = steps.flatMap (fun step => step.toSpec.toRide.word) ++ pWord phase.val := by
    simp [σ, specs, FlowFinishSchedule.word, List.flatMap_map]
  have hfin : phase.val ≤ n - 1 := by have := ZMod.val_lt phase; omega
  have flowCap : ∀ spec ∈ specs, spec.f ≤ n - sRank := by
    intro spec hspec
    obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hspec
    have hm := ridesSteps_f_mem hs2 rides source fit step hstep
    obtain ⟨edge, hedge, hval⟩ := List.mem_map.mp hm
    change step.f ≤ n - sRank
    rw [← hval, (finRides_f_mem _ _ _ _ _ _ hedge).1]
    exact flow.flowD_le _
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [word, run_append, run_rotation]
    exact rotate_eq_of_flowForests mid target.forest realized target.realizes
      target.portsDistinct gapMatch target.gapsMatchPorts same gaps phase aligned
  · exact flowFinish_openChain_fusionFree hn F s σ
      (openRideChain_of_specs hn F s specs (openRideSpecsValid_of_gapSteps hn F s steps valid))
  · apply finishSchedule_of_specs_budget n sRank source.hs (portsDistinct_card_le source hD)
      specs phase.val _ (valid.legs_of_zero_occupied hn hzero) flowCap hfin
    simp only [specs, List.length_map, steps, ridesSteps_length]
    exact finRides_length_le _ _ _ _ _
  · intro r hr
    obtain ⟨spec, hspec, rfl⟩ := List.mem_map.mp hr
    exact flowCap spec hspec

end FusionLogEn
