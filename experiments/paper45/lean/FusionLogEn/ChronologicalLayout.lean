import FusionLogEn.ParseIntervalLog
import FusionLogReplay.RankLedger

/-! # Greedy layout in the order of the actual complete fusion log -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogReplay Finset

variable {n : ℕ} [NeZero n]

theorem completeFusionLog_eq_eventTrace (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (word : List Letter) : completeFusionLog F s word = eventTrace F s word := by
  let start : FusionLogCompression.LoggedExecution n (ZMod n) := ⟨s, []⟩
  exact (runLogged_fullLog_eq_completeFusionLog F start word).symm.trans
    (runLogged_fullLog F start word)

private def updatePacketSet (packets : Finset (Finset (ZMod n)))
    (event : FusionRecord (ZMod n)) : Finset (Finset (ZMod n)) :=
  insert event.result ((packets.erase event.left).erase event.right)

private theorem packetSet_run_eq_fold_log (hn : 2 ≤ n)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (ordered : SourceOrdered s.placed)
    (word : List Letter) :
    packetSet (run F s word).placed =
      (completeFusionLog F s word).foldl updatePacketSet (packetSet s.placed) := by
  simp only [completeFusionLog_eq_eventTrace]
  induction word generalizing s with
  | nil => rfl
  | cons a rest ih =>
      have next := ih (step F s a) (step_ordered F s a hn ordered)
      change packetSet (run F (step F s a) rest).placed = _
      rw [next, eventTrace, List.foldl_append]
      congr 1
      cases he : effectiveEvent s a with
      | none => exact packetSet_step_of_noEvent F s a he
      | some event =>
          cases a with
          | p => simp [effectiveEvent] at he
          | d =>
              cases h0 : s.placed 0 with
              | none => simp [effectiveEvent, h0] at he
              | some A =>
                  cases h1 : s.placed 1 with
                  | none => simp [effectiveEvent, h0, h1] at he
                  | some B =>
                      have eq : (⟨A, B, A ∪ B⟩ : FusionRecord (ZMod n)) = event := by
                        simpa [effectiveEvent, h0, h1] using he
                      subst event
                      change packetSet (stepDefect F s).placed = updatePacketSet _ _
                      rw [stepDefect_placed]
                      exact packetSet_fusion _ A B (sourceOrdered_uniquePackets _ ordered) h0 h1

theorem StrongParked.packet_at_start {P : Placement n (Finset (ZMod n))}
    {origin a : ZMod n} (parked : StrongParked P origin) {k : ℕ}
    (hk : 0 < k) (hkn : k < n) (member : cyclicInterval a k ∈ packetSet P) :
    P (a - origin) = some (cyclicInterval a k) := by
  obtain ⟨q, hq⟩ := (mem_packetSet _ _).mp member
  obtain ⟨l, _, hln, hEq⟩ := parked.1 q _ hq
  have hkl := cyclicInterval_eq_card (le_of_lt hkn) hln hEq
  subst l
  have ha := cyclicInterval_start_unique hk hkn hEq
  have hsite : a - origin = q := by rw [ha]; abel
  rw [hsite]
  exact hq

/-- The other named packets occupy at least one atom each. -/
theorem packet_card_le_rank_loss (P : Placement n (Finset (ZMod n)))
    (ordered : SourceOrdered P) (B : Finset (ZMod n)) (member : B ∈ packetSet P) :
    B.card + packetRank P ≤ n + 1 := by
  classical
  have disj : (↑(packetSet P) : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    intro A hA C hC ne
    obtain ⟨q, hq⟩ := (mem_packetSet _ _).mp hA
    obtain ⟨r, hr⟩ := (mem_packetSet _ _).mp hC
    exact sourceOrdered_site_disjoint P ordered q r A C hq hr
      (fun e => ne (Option.some.inj (hq.symm.trans (e ▸ hr))))
  have total : (∑ A ∈ packetSet P, A.card) ≤ n := by
    have hcard := Finset.card_biUnion disj
    simp only [id_eq] at hcard
    rw [← hcard]
    simpa using Finset.card_le_univ ((packetSet P).biUnion id)
  have others : ((packetSet P).erase B).card ≤ ∑ A ∈ (packetSet P).erase B, A.card := by
    calc
      _ = ∑ _A ∈ (packetSet P).erase B, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun A hA => by
        obtain ⟨q, hq⟩ := (mem_packetSet _ _).mp (Finset.mem_of_mem_erase hA)
        exact Finset.card_pos.mpr (sourceOrdered_packet_nonempty P ordered q A hq))
  have hsum := Finset.sum_erase_add (packetSet P) (fun A => A.card) member
  rw [Finset.card_erase_of_mem member] at others
  have positive := Finset.card_pos.mpr ⟨B, member⟩
  unfold packetRank
  omega

/-- Replay the next record from its actual ordered parents. The actual
placement supplies the record, while the parked placement supplies the route. -/
theorem chronologicalLayout (hn : 3 ≤ n) (F : Finset (ZMod n))
    (H : List (FusionRecord (ZMod n))) (actual source : Execution n (ZMod n))
    (word : List Letter) (origin : ZMod n)
    (logEq : completeFusionLog F actual word = H)
    (ordered : SourceOrdered actual.placed) (chained : IntervalChained actual.placed)
    (orderedSource : SourceOrdered source.placed) (parked : StrongParked source.placed origin)
    (occ : source.placed 0 ≠ none) (packets : packetSet source.placed = packetSet actual.placed) :
    ∃ ms : List (IntervalMerge n),
      ms.map IntervalMerge.toRecord = H ∧ LayoutChain F source origin ms ∧
      packetSet (run F source (layoutChainWord origin ms)).placed =
        packetSet (run F actual word).placed ∧
      ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV + packetRank actual.placed ≤ n + i + 2 := by
  induction H generalizing actual source word origin with
  | nil =>
      have free := (completeFusionLog_eq_nil_iff_fusionFree F actual word).mp logEq
      refine ⟨[], rfl, .nil parked occ, ?_, by simp⟩
      exact packets.trans (packetSet_run_of_fusionFree F actual word free).symm
  | cons event rest ih =>
      obtain ⟨pre, post, hw, free, h0, h1, hresult, htail⟩ :=
        completeFusionLog_first F actual word event rest logEq
      let before := run F actual pre
      let after := step F before .d
      have orderedBefore := run_ordered F actual pre (by omega) ordered
      have orderedAfter := step_ordered F before .d (by omega) orderedBefore
      have chainedBefore := intervalChained_run (by omega) F chained pre
      obtain ⟨m, hm⟩ := chainedBefore.fusion_record (by omega) h0 h1
      have eventShape : (⟨event.left, event.right, event.left ∪ event.right⟩ :
          FusionRecord (ZMod n)) = event := by
        cases event
        simp only at hresult
        exact congrArg (fun B => FusionRecord.mk _ _ B) hresult.symm
      have eventEq : event = m.toRecord := eventShape.symm.trans hm
      have hleft : before.placed 0 = some m.U := by
        simpa only [eventEq, IntervalMerge.toRecord] using h0
      have hright : before.placed 1 = some m.V := by
        simpa only [eventEq, IntervalMerge.toRecord] using h1
      have sameBefore :=
        packets.trans (packetSet_run_of_fusionFree F actual pre free).symm
      have atLeft : source.placed (m.a - origin) = some m.U :=
        parked.packet_at_start m.hkU0 m.hkUn
          (sameBefore.symm ▸ (mem_packetSet _ _).mpr ⟨0, hleft⟩)
      have atRight : source.placed (m.a - origin + (m.kU : ZMod n)) = some m.V := by
        have h := parked.packet_at_start m.hkV0 (by have := m.hsum; have := m.hkU0; omega)
          (sameBefore.symm ▸ (mem_packetSet _ _).mpr ⟨1, hright⟩)
        rwa [show m.a + (m.kU : ZMod n) - origin =
          m.a - origin + (m.kU : ZMod n) by abel] at h
      let stage := stageWordFrom (m.target origin) m.kU
      let next := run F source stage
      obtain ⟨parkedNext, atZero, stageLog⟩ :=
        interval_stage_from_strongParked (by omega) F source origin m parked atLeft atRight
      have stageTrace : completeFusionLog F source stage = [event] := by
        have heq : m.toRecord =
            ⟨m.U, m.V, cyclicInterval m.a (m.kU + m.kV)⟩ := by
          unfold IntervalMerge.toRecord
          exact congrArg (fun B => FusionRecord.mk m.U m.V B) m.toRecord_result
        simpa only [stage, eventEq, heq] using stageLog
      have afterTrace : completeFusionLog F before [.d] = [event] := by
        simp [before, completeFusionLog, h0, h1, eventShape]
      have sameAfter : packetSet next.placed = packetSet after.placed := by
        change packetSet (run F source stage).placed = packetSet (run F before [.d]).placed
        rw [packetSet_run_eq_fold_log (by omega) F source orderedSource,
          packetSet_run_eq_fold_log (by omega) F before orderedBefore,
          stageTrace, afterTrace, sameBefore]
      have rankDrop : packetRank after.placed + 1 = packetRank actual.placed := by
        have hbefore : packetRank before.placed = packetRank actual.placed := by
          exact congrArg Finset.card (packetSet_run_of_fusionFree F actual pre free)
        have hdrop := packetRank_fusion_drop before.placed orderedBefore
          m.U m.V hn hleft hright
        change packetRank (stepDefect F before).placed + 1 = _
        rw [stepDefect_placed, hdrop]
        exact hbefore
      have resultMember : cyclicInterval m.a (m.kU + m.kV) ∈ packetSet after.placed := by
        rw [← sameAfter]
        exact (mem_packetSet _ _).mpr ⟨0, atZero⟩
      have resultBound := packet_card_le_rank_loss _ orderedAfter _ resultMember
      rw [cyclicInterval_card m.a m.hsum] at resultBound
      obtain ⟨ms, eq, layout, sameFinal, bound⟩ :=
        ih after next post m.a htail orderedAfter
          (intervalChained_step (by omega) F chainedBefore .d)
          (run_ordered F source stage (by omega) orderedSource) parkedNext
          (by rw [atZero]; exact Option.some_ne_none _) sameAfter
      refine ⟨m :: ms, by simp [eventEq, eq], .cons parked occ atLeft atRight layout, ?_, ?_⟩
      · rw [layoutChainWord, run_append, hw, run_append]
        exact sameFinal
      · intro i hi
        cases i with
        | zero =>
            change m.kU + m.kV + packetRank after.placed ≤ n + 1 at resultBound
            change packetRank after.placed + 1 = packetRank actual.placed at rankDrop
            simp only [List.getElem_cons_zero, Nat.add_zero]
            omega
        | succ i =>
            have hi' : i < ms.length := by simp only [List.length_cons] at hi; omega
            have h := bound i hi'
            simp only [List.getElem_cons_succ]
            change packetRank after.placed + 1 = packetRank actual.placed at rankDrop
            omega

theorem singleton_packetRank : packetRank (singletonExecution n).placed = n := by
  rw [packetRank_eq_occupied _ (sourceOrdered_uniquePackets _ singletonExecution_ordered)]
  have all : occupiedSites (singletonExecution n).placed = univ := by
    ext q
    simp [occupiedSites, singletonExecution]
  simp [all, ZMod.card]

/-- Exact chronological replay from the singleton seed. The terminal source
has the cursor at an occupied site and carries the original named partition. -/
theorem chronologicalLayout_from_seed (hn : 3 ≤ n) (F : Finset (ZMod n)) (w : List Letter) :
    ∃ ms : List (IntervalMerge n),
      LayoutChain F (singletonExecution n) 0 ms ∧
      ms.map IntervalMerge.toRecord = completeFusionLog F (singletonExecution n) w ∧
      packetSet (run F (singletonExecution n) (layoutChainWord 0 ms)).placed =
        packetSet (run F (singletonExecution n) w).placed ∧
      ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2 := by
  let seed := singletonExecution n
  have rankSeed : packetRank seed.placed = n := singleton_packetRank
  obtain ⟨ms, eq, layout, same, size⟩ :=
    chronologicalLayout hn F _ seed seed w 0 rfl singletonExecution_ordered
      (seed_intervalChained (by omega)) singletonExecution_ordered seed_strongParked
      (by simp [seed, singletonExecution]) rfl
  refine ⟨ms, layout, eq, same, ?_⟩
  intro i hi
  have h := size i hi
  omega

end FusionLogEn
