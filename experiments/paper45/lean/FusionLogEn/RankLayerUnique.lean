import FusionLogEn.RankLayerExact
import FusionLogEn.CarrierPrefixLayoutTight

/-! # Unique joint distance maximizers at intermediate ranks -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogReplay Finset
open RadiusArith

variable {n : ℕ} [NeZero n]

/-- Expose the fusion and finishing parts of a chronological representative
for separate equality arguments. -/
theorem chronologicalLayout_with_finish (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) :
    let seed := singletonExecution n
    let r := packetRank (run F seed word).placed
    ∃ (ms : List (IntervalMerge n)) (schedule : FlowFinishSchedule n),
      LayoutChain F seed 0 ms ∧ ms.length = n - r ∧
      (∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2) ∧
      SameJointObject F (layoutChainWord 0 ms ++ schedule.word) word ∧
      completeFusionLog F (run F seed (layoutChainWord 0 ms)) schedule.word = [] ∧
      FlowFinishBudget n r schedule ∧ (∀ ride ∈ schedule.rides, ride.f ≤ n - r) := by
  let seed := singletonExecution n
  let target := run F seed word
  obtain ⟨ms, chain, records, packetEq, mergeBound⟩ :=
    chronologicalLayout_from_seed hn F word
  let layout := layoutChainWord (0 : ZMod n) ms
  let source := run F seed layout
  have sourceOrdered := run_ordered F seed layout (by omega) singletonExecution_ordered
  have targetOrdered := run_ordered F seed word (by omega) singletonExecution_ordered
  have sourceIntervals := intervalChained_run (by omega : 2 ≤ n) F
    (seed_intervalChained (by omega)) layout
  have anchor : source.placed 0 ≠ none := (chain.final_strongParked F).2
  obtain ⟨schedule, endpoint, noFusions, budget, _, cap⟩ :=
    finish_actual_endpoint (by omega) F source target.placed
      sourceOrdered targetOrdered sourceIntervals packetEq anchor
  have hlen : ms.length = n - packetRank target.placed := by
    have ledger := packetRank_run_ledger F seed word hn singletonExecution_ordered
    rw [← completeFusionLog_eq_eventTrace, singleton_packetRank] at ledger
    have logLength := congrArg List.length records
    simp only [List.length_map] at logLength
    have msLogLength :
        ms.length = (completeFusionLog F seed word).length := by
      simpa only [List.length_map] using logLength
    change packetRank target.placed + (completeFusionLog F seed word).length = n at ledger
    omega
  refine ⟨ms, schedule, chain, hlen, mergeBound, ⟨?_, ?_⟩, noFusions, budget, cap⟩
  · have replayLog := (layoutChain_completeFusionLog (by omega) F chain).trans records
    rw [completeFusionLog_append, replayLog, noFusions, List.append_nil]
  · rw [run_append]
    exact endpoint

/-- A joint object of intermediate rank attains the layer bound exactly when
its complete ordered log and literal endpoint are those of the packed target. -/
theorem joint_intermediate_rank_unique_attainer (hn : 3 ≤ n) (s : ℕ)
    (hs : 2 ≤ s) (hsn : s < n) (word : List Letter)
    (hrank : packetRank (run (allRSelectedPair n) (singletonExecution n) word).placed = s) :
    SameJointObject (allRSelectedPair n) word (packedCarrierWord n (n - s)) ↔
      ∀ representative, SameJointObject (allRSelectedPair n) representative word →
        M n s ≤ representative.length := by
  let F := allRSelectedPair n
  let seed := singletonExecution n
  let j := n - s
  have hj : 1 ≤ j := by omega
  have hjn : j + 2 ≤ n := by omega
  have hsj : n - j = s := by omega
  constructor
  · intro named representative same
    have length := (packedCarrierWord_exact_distance hn j hj hjn).2
      ⟨representative, ⟨same.1.trans named.1, same.2.trans named.2⟩, rfl⟩
    simpa only [hsj] using length
  · intro lower
    obtain ⟨ms, schedule, chain, hlen, mergeBound, same, noFusions, budget, cap⟩ :=
      chronologicalLayout_with_finish hn F word
    change packetRank (run F seed word).placed = s at hrank
    rw [hrank] at hlen budget cap
    let layout := layoutChainWord (0 : ZMod n) ms
    let size := layoutChainKs (0 : ZMod n) ms
    let site := layoutChainVs (0 : ZMod n) ms
    let leg := fun i => rotToPort1 (site i) + size i - 1
    have sizes : ∀ i < j, size i ≤ i + 1 := by
      intro i hi
      have hi' : i < ms.length := by omega
      have bound := mergeBound i hi'
      have positive := ms[i].hkV0
      change layoutChainKs 0 ms i ≤ i + 1
      rw [layoutChainKs_get 0 ms i hi']
      omega
    have first : leg 0 ≤ n - 1 := by
      have hsize := sizes 0 (by omega)
      have hrot := rotToPort1_lt (site 0)
      dsimp only [leg]
      omega
    have legs : ∀ i, 1 ≤ i → i < j → leg i ≤ n := by
      intro i hi hi'
      exact (layoutChain_legOk (by omega) F chain i hi (by omega)).2.2
    have stageSum : layout.length = ∑ i ∈ range j, (leg i + size i) := by
      dsimp only [layout]
      rw [layoutChainWord_length_eq_sum, hlen]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < j := Finset.mem_range.mp hi
      exact stageWordFrom_length_leg_k _ (layoutChainKs_spec 0 ms i (by omega)).1
    let fusionBudget := 2 * ((n - 1) + n * (j - 1)) + j * (j + 1)
    let finishBudget := s * (n - 1) + (s - 1) * j
    have hFusion : 2 * layout.length ≤ fusionBudget := by
      rw [stageSum]
      exact greedy_phase_bound n j hj leg size first legs sizes
    have hFinish : schedule.word.length ≤ finishBudget :=
      flowFinishSchedule_length_le_budget s schedule budget
    have hTotal : fusionBudget + 2 * finishBudget = 2 * M n s := by
      have hCost := packed_cost_eq (n := n) j hj (by omega)
      rw [hsj, mul_comm j (s - 1)] at hCost
      have even := (Nat.even_mul_pred_self (j + 1)).two_dvd
      rw [Nat.add_sub_cancel, Nat.mul_comm] at even
      have hHalf := Nat.mul_div_cancel' even
      dsimp only [fusionBudget, finishBudget]
      omega
    have hLower : M n s ≤ (layout ++ schedule.word).length := lower _ same
    rw [List.length_append] at hLower
    have hFusionEq : 2 * layout.length = fusionBudget := by omega
    have hFinishEq : schedule.word.length = finishBudget := by omega
    rw [stageSum] at hFusionEq
    obtain ⟨tightFirst, tightLegs, tightSizes⟩ :=
      greedy_phase_eq n j hj leg size first legs sizes hFusionEq
    have layoutEq : layout = farPrefixWord n j :=
      layout_eq_farPrefix_of_tight hn ms j hlen hj (by omega) tightFirst tightLegs tightSizes
    have pfxSpec := farPrefixWord_spec hn j hj (by omega)
    have witness := packedCarrierWord_spec hn j hj (by omega)
    have sourceEq : (run F seed layout).placed = mapPlaced (shift n) (allRBoundaryPlaced j) := by
      rw [layoutEq]
      exact pfxSpec.2
    have finishEq : (run F (run F seed layout) schedule.word).placed =
        packedCarrierEndpoint n j := by
      apply packedCarrierEndpoint_of_tight_finish hn F _ j hj hjn sourceEq schedule
      · rwa [hsj]
      · rwa [hsj]
      · rw [hsj]
        exact hFinishEq
    constructor
    · have replayLog : completeFusionLog F seed (layout ++ schedule.word) =
          (farLog n).take j := by
        rw [completeFusionLog_append, noFusions, List.append_nil, layoutEq]
        exact pfxSpec.1
      exact same.1.symm.trans (replayLog.trans witness.1.symm)
    · have replayEndpoint := same.2
      rw [run_append, finishEq] at replayEndpoint
      exact replayEndpoint.symm.trans witness.2.symm

end FusionLogEn
