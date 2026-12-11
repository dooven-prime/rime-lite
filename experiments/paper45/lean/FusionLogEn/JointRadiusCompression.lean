import FusionLogEn.ActualFlowTargets
import FusionLogEn.ChronologicalLayout

/-! # Joint complete-log and literal-endpoint representatives -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay Finset
open FusionLogEn.RadiusArith

variable {n : ℕ} [NeZero n]

private theorem layoutChainWord_eq_indexed (origin : ZMod n) (ms : List (IntervalMerge n)) :
    layoutChainWord origin ms = (List.range ms.length).flatMap
      (fun i => stageWordFrom (layoutChainVs origin ms i) (layoutChainKs origin ms i)) := by
  induction ms generalizing origin with
  | nil => rfl
  | cons m rest ih =>
      rw [layoutChainWord, ih m.a, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]
      simp [layoutChainVs, layoutChainKs]

private theorem layout_eq_farBody_of_tight (hn : 3 ≤ n)
    (ms : List (IntervalMerge n)) (hlen : ms.length = n - 1)
    (hfirst : rotToPort1 (layoutChainVs 0 ms 0) + layoutChainKs 0 ms 0 - 1 = n - 1)
    (hlegs : ∀ i, 1 ≤ i → i < n - 1 →
      rotToPort1 (layoutChainVs 0 ms i) + layoutChainKs 0 ms i - 1 = n)
    (hks : ∀ i < n - 1, layoutChainKs 0 ms i = i + 1) :
    layoutChainWord 0 ms = pWord (n - 1) ++ allRBody n := by
  let stage := fun i => stageWordFrom (layoutChainVs 0 ms i) (layoutChainKs 0 ms i)
  have headSize := hks 0 (by omega)
  have headRot : rotToPort1 (layoutChainVs 0 ms 0) = n - 1 := by omega
  have head : stage 0 = pWord (n - 1) ++ [.d] := by
    simp [stage, stageWordFrom, stageWord, headSize, headRot, rideWord, pdWord]
  have tail : (List.range (n - 2)).flatMap (fun i => stage (i + 1)) =
      allRStages n (n - 2) := by
    unfold allRStages
    apply List.flatMap_congr
    intro i hi
    have hi' : i + 1 < n - 1 := by have := List.mem_range.mp hi; omega
    have size := hks (i + 1) hi'
    have leg := hlegs (i + 1) (by omega) hi'
    have rot : rotToPort1 (layoutChainVs 0 ms (i + 1)) = n - (i + 1) := by omega
    simp [stage, stageWordFrom, stageWord, size, rot, rideWord, allRStage, List.append_assoc]
  have indices : List.range (n - 1) = 0 :: (List.range (n - 2)).map Nat.succ := by
    rw [show n - 1 = (n - 2) + 1 by omega, List.range_succ_eq_map]
  rw [layoutChainWord_eq_indexed, hlen, indices, List.flatMap_cons, List.flatMap_map]
  change stage 0 ++ (List.range (n - 2)).flatMap (fun i => stage (i + 1)) = _
  rw [head, tail, allRBody, List.append_assoc]

omit [NeZero n] in
/-- The full-rank budget is strictly below the joint radius. -/
private theorem fullRank_budget_lt_R (hn : 3 ≤ n) : n - 1 < R n := by
  rw [R_eq_twoR_div]
  have h : 2 * (n + 1) ≤ twoR n :=
    Nat.mul_le_mul_right (n + 1) (by omega : 2 ≤ 3 * n - 4)
  omega

/-- Every real singleton-seed history has a representative with the same
chronological fusion log and the same literal terminal placement, within the
rank-sensitive budget. Equality at the uniform radius forces the constructed
representative itself to be the explicit far word. -/
private theorem joint_representative_with_tight_case (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) :
    let r := packetRank (run F (singletonExecution n) word).placed
    ∃ representative : List Letter,
      completeFusionLog F (singletonExecution n) representative =
        completeFusionLog F (singletonExecution n) word ∧
      (run F (singletonExecution n) representative).placed =
        (run F (singletonExecution n) word).placed ∧
      (representative.length ≤ if r = n then n - 1 else M n r) ∧
      (representative.length = R n → representative = farWord n) := by
  let seed := singletonExecution n
  let target := run F seed word
  let r := packetRank target.placed
  obtain ⟨ms, chain, records, packetEq, mergeBound⟩ :=
    chronologicalLayout_from_seed hn F word
  let layout := layoutChainWord (0 : ZMod n) ms
  let source := run F seed layout
  have sourceOrdered : SourceOrdered source.placed :=
    run_ordered F seed layout (by omega) singletonExecution_ordered
  have targetOrdered : SourceOrdered target.placed :=
    run_ordered F seed word (by omega) singletonExecution_ordered
  have sourceIntervals : IntervalChained source.placed :=
    intervalChained_run (by omega) F (seed_intervalChained (by omega)) layout
  have anchor : source.placed 0 ≠ none := (chain.final_strongParked F).2
  obtain ⟨schedule, endpoint, noFusions, budget, boundaryCost, _⟩ :=
    finish_actual_endpoint (by omega) F source target.placed
      sourceOrdered targetOrdered sourceIntervals packetEq anchor
  have hlog : completeFusionLog F seed (layout ++ schedule.word) =
      completeFusionLog F seed word := by
    have replayLog : completeFusionLog F seed layout = completeFusionLog F seed word :=
      (layoutChain_completeFusionLog (by omega) F chain).trans records
    rw [completeFusionLog_append, replayLog, noFusions, List.append_nil]
  have hend : (run F seed (layout ++ schedule.word)).placed = target.placed := by
    rw [run_append]
    exact endpoint
  refine ⟨layout ++ schedule.word, hlog, hend, ?_⟩
  change ((layout ++ schedule.word).length ≤ if r = n then n - 1 else M n r) ∧ _
  have hr : 1 ≤ r := budget.hs
  have hnRank : r ≤ n := budget.hsn
  have hmergeLength : ms.length = n - r := by
    have ledger := packetRank_run_ledger F seed word hn singletonExecution_ordered
    rw [← completeFusionLog_eq_eventTrace F seed word, singleton_packetRank] at ledger
    have logLength := congrArg List.length records
    simp only [List.length_map] at logLength
    change r + (completeFusionLog F seed word).length = n at ledger
    change ms.length = (completeFusionLog F seed word).length at logLength
    omega
  by_cases hfull : r = n
  · have hms : ms = [] := List.length_eq_zero_iff.mp (by omega)
    have hcost : (layout ++ schedule.word).length ≤ n - 1 := by
      simpa only [layout, hms, layoutChainWord, List.nil_append]
      using boundaryCost (Or.inr hfull)
    rw [if_pos hfull]
    exact ⟨hcost, fun hm => ((hcost.trans_lt (fullRank_budget_lt_R hn)).ne hm).elim⟩
  · rw [if_neg hfull]
    have hrn : r + 1 ≤ n := by omega
    let ks := layoutChainKs (0 : ZMod n) ms
    let vs := layoutChainVs (0 : ZMod n) ms
    let legs := fun i => rotToPort1 (vs i) + ks i - 1
    have hks : ∀ i < n - r, ks i ≤ i + 1 := by
      intro i hi
      have hi' : i < ms.length := hmergeLength ▸ hi
      have hbound := mergeBound i hi'
      have hkv := ms[i].hkV0
      change layoutChainKs 0 ms i ≤ i + 1
      rw [layoutChainKs_get 0 ms i hi']
      omega
    have h0 : legs 0 ≤ n - 1 := by
      have hsize := hks 0 (by omega)
      have hrot := rotToPort1_lt (vs 0)
      dsimp only [legs]
      omega
    have hlegs : ∀ i, 1 ≤ i → i < n - r → legs i ≤ n := by
      intro i hi hi'
      exact (layoutChain_legOk (by omega) F chain i hi (hmergeLength ▸ hi')).2.2
    have hstage : ∀ i < n - r, (stageWordFrom (vs i) (ks i)).length = legs i + ks i := by
      intro i hi
      exact stageWordFrom_length_leg_k _
        (layoutChainKs_spec 0 ms i (hmergeLength ▸ hi)).1
    have hsum : layout.length = ∑ i ∈ range (n - r), (stageWordFrom (vs i) (ks i)).length := by
      have h := layoutChainWord_length_eq_sum (0 : ZMod n) ms
      rw [hmergeLength] at h
      exact h
    have htotal := staged_layout_with_finish_le_twoM n r hr hrn
      (fun i => (stageWordFrom (vs i) (ks i)).length) schedule
      legs ks hstage h0 hlegs hks budget
    rw [← hsum] at htotal
    refine ⟨?_, ?_⟩
    · have budgetNonnegative : r * (r + 1) ≤ twoR n + 2 := by
        have h := total_identity n r hr hrn
        omega
      unfold twoM at htotal
      rw [List.length_append]
      simp only [M, R_eq_twoR_div]
      omega
    · intro tight
      have hrOne : r = 1 := by
        by_contra ne
        have hstrict := twoM_add_four_le_twoR n r (by omega) hrn
        rw [List.length_append, R_eq_twoR_div] at tight
        omega
      have hlen : ms.length = n - 1 := by rw [hmergeLength, hrOne]
      have noRides : schedule.rides = [] :=
        List.length_eq_zero_iff.mp (by have h := budget.hcard; omega)
      have tail : schedule.word = pWord schedule.finalRot := by
        simp [FlowFinishSchedule.word, noRides]
      have stageSum : layout.length = ∑ i ∈ range (n - r), (legs i + ks i) := by
        rw [hsum]
        exact Finset.sum_congr rfl (fun i hi => hstage i (Finset.mem_range.mp hi))
      have stageBound := greedy_phase_bound n (n - r) (by omega) legs ks h0 hlegs hks
      rw [← stageSum, hrOne, show n - 1 - 1 = n - 2 by omega,
        show n - 1 + 1 = n by omega, greedy_phase_max_double n hn] at stageBound
      have hfin := budget.hfin
      have hR : R n = (allRBody n).length + 2 * (n - 1) :=
        (allRBody_two_tails_eq_R hn).symm
      rw [List.length_append, tail, pWord_length, hR] at tight
      have hphase : layout.length = (allRBody n).length + (n - 1) := by omega
      have htail : schedule.finalRot = n - 1 := by omega
      have sumTight : 2 * (∑ i ∈ range (n - r), (legs i + ks i)) =
          2 * ((n - 1) + n * (n - r - 1)) + (n - r) * (n - r + 1) := by
        rw [← stageSum, hphase, hrOne, show n - 1 - 1 = n - 2 by omega,
          show n - 1 + 1 = n by omega, greedy_phase_max_double n hn]
      obtain ⟨first, other, size⟩ :=
        greedy_phase_eq n (n - r) (by omega) legs ks h0 hlegs hks sumTight
      have farLayout : layout = pWord (n - 1) ++ allRBody n :=
        layout_eq_farBody_of_tight hn ms hlen first
          (fun i hi hj => other i hi (by omega)) (fun i hi => size i (by omega))
      rw [farLayout, tail, htail, farWord, allRCanonicalWord_eq_body_tail, List.append_assoc]

/-- A single representative realizes the complete ordered log and literal
endpoint within the rank-sensitive budget of Theorem A. -/
theorem joint_representative_le_rank_bound (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) :
    let r := packetRank (run F (singletonExecution n) word).placed
    ∃ representative : List Letter,
      completeFusionLog F (singletonExecution n) representative =
        completeFusionLog F (singletonExecution n) word ∧
      (run F (singletonExecution n) representative).placed =
        (run F (singletonExecution n) word).placed ∧
      representative.length ≤ if r = n then n - 1 else M n r := by
  obtain ⟨representative, log, endpoint, cost, _⟩ :=
    joint_representative_with_tight_case hn F word
  exact ⟨representative, log, endpoint, cost⟩

omit [NeZero n] in
private theorem joint_rank_budget_le_R (hn : 3 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    (if r = n then n - 1 else M n r) ≤ R n := by
  by_cases hfull : r = n
  · rw [if_pos hfull]; exact (fullRank_budget_lt_R hn).le
  · rw [if_neg hfull]
    have h : 2 ≤ r * (r + 1) := by nlinarith
    unfold M
    omega

/-- Uniform joint radius upper bound, preserving both components on one word. -/
theorem joint_representative_le_R (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) :
    ∃ representative : List Letter,
      completeFusionLog F (singletonExecution n) representative =
        completeFusionLog F (singletonExecution n) word ∧
      (run F (singletonExecution n) representative).placed =
        (run F (singletonExecution n) word).placed ∧
      representative.length ≤ R n := by
  obtain ⟨representative, log, endpoint, hlength⟩ :=
    joint_representative_le_rank_bound hn F word
  have ordered := run_ordered F (singletonExecution n) word (by omega) singletonExecution_ordered
  have hr : 1 ≤ packetRank (run F (singletonExecution n) word).placed := by
    unfold packetRank
    rw [packetSet_eq_placedBlocks _ ordered]
    exact sourceOrdered_blocks_card_pos _ ordered
  exact ⟨representative, log, endpoint, hlength.trans (joint_rank_budget_le_R hn hr)⟩

/-- The least uniform bound equals the exact distance of the far object. -/
theorem joint_radius_exact (hn : 3 ≤ n) :
    IsLeast { B : ℕ | ∀ word : List Letter, ∃ representative : List Letter,
      completeFusionLog (allRSelectedPair n) (singletonExecution n) representative =
        completeFusionLog (allRSelectedPair n) (singletonExecution n) word ∧
      (run (allRSelectedPair n) (singletonExecution n) representative).placed =
        (run (allRSelectedPair n) (singletonExecution n) word).placed ∧
      representative.length ≤ B } (R n) := by
  refine ⟨joint_representative_le_R hn (allRSelectedPair n), ?_⟩
  intro B hB
  obtain ⟨word, logEq, placeEq, cost⟩ := hB (farWord n)
  have far : RealizesFar (n := n) word :=
    ⟨logEq.trans (farWord_realizes hn).log_eq, placeEq.trans (farWord_realizes hn).endpoint_eq⟩
  exact (far.length_lower_bound hn).trans cost

/-- The only joint object with no representative shorter than the radius is
the far log paired with the full packet at site `n - 1`. -/
theorem joint_radius_unique_attainer (hn : 3 ≤ n) (word : List Letter) :
    RealizesFar (n := n) word ↔
    ∀ representative : List Letter,
      completeFusionLog (allRSelectedPair n) (singletonExecution n) representative =
        completeFusionLog (allRSelectedPair n) (singletonExecution n) word →
      (run (allRSelectedPair n) (singletonExecution n) representative).placed =
        (run (allRSelectedPair n) (singletonExecution n) word).placed →
      R n ≤ representative.length := by
  constructor
  · intro far representative log endpoint
    exact RealizesFar.length_lower_bound hn ⟨log.trans far.log_eq, endpoint.trans far.endpoint_eq⟩
  · intro lower
    let F := allRSelectedPair n
    obtain ⟨representative, log, endpoint, cost, tight⟩ :=
      joint_representative_with_tight_case hn F word
    have ordered := run_ordered F (singletonExecution n) word (by omega) singletonExecution_ordered
    have hr : 1 ≤ packetRank (run F (singletonExecution n) word).placed := by
      unfold packetRank
      rw [packetSet_eq_placedBlocks _ ordered]
      exact sourceOrdered_blocks_card_pos _ ordered
    have eq := tight (le_antisymm (cost.trans (joint_rank_budget_le_R hn hr))
      (lower representative log endpoint))
    subst representative
    exact ⟨log.symm.trans (farWord_realizes hn).log_eq,
      endpoint.symm.trans (farWord_realizes hn).endpoint_eq⟩

end FusionLogEn
