import RSR2History.PackedForestReplay
import RSR2History.LowerSurvivorPath

/-! Replay with an independently chosen packed lower path and a possibly
nonempty final lower layer. Both terminal routes are charged separately. -/

namespace RSR2History
open RSR2.Parametric AllRTransfer

/-- The exact event log determines the lower cyclic signature from any
fixed lower cyclic source. Upper insertion geometry need not be unique. -/
theorem CyclicEventPath.lower_target_compatible
    {n : Nat} {P P' Q Q' : Placement n} {H : List (EffectiveEvent n)}
    (first : CyclicEventPath P H Q) (second : CyclicEventPath P' H Q')
    (same : (cyclicSignature P false).IsRotated (cyclicSignature P' false)) :
    (cyclicSignature Q false).IsRotated (cyclicSignature Q' false) := by
  induction first generalizing P' with
  | nil left =>
      cases second with
      | nil right => exact (left false).symm.trans (same.trans (right false))
  | cons edge _ ih =>
      cases second with
      | cons edge' tail' => exact ih tail' (edge.lower_target_compatible edge' same)

/-- One account keeps the original forest trace, the reserved replay and
each final silent route on the same chain of physical placements. -/
structure LowerSurvivorReplayAccount (n : Nat) [NeZero n] (hn : 1 < n) (Q : Placement n)
    (H : List (EffectiveEvent n)) (terminal : List (UpperFusionTree n))
    (lowerCost : Nat) where
  trace : UpperForestTrace (seed n) 0 [] H Q (logTransferCount H) terminal
  site : Nat → Fin n
  site_index : ∀ i ∈ forestLeaves terminal, (site i).val = (forestLeaves terminal).idxOf i
  finalCursor : Fin n
  schedule : PackedCursorSchedule site 0 [] (site 0) H (logTransferCount H) terminal finalCursor
  intermediate : Placement n
  afterLower : Placement n
  replayWord : List Letter
  lowerFinish : List Letter
  upperFinish : List Letter
  prefix_run : runLogged n hn (seed n) replayWord = some (intermediate, H)
  lower_finish_run : runLogged n hn intermediate lowerFinish = some (afterLower, [])
  afterLower_upper : layerSlots afterLower true = layerSlots intermediate true
  afterLower_lower : layerSlots afterLower false = layerSlots Q false
  reserved : UpperReservedReplay intermediate finalCursor (logTransferCount H) terminal
    terminal (forestLeaves terminal) site
  upper_finish_run : runLogged n hn afterLower upperFinish = some (Q, [])
  prefix_length : replayWord.length = lowerCost + schedule.cost
  lower_bound : lowerFinish.length ≤ layerBudget n (layerRank Q false)
  upper_bound : upperFinish.length ≤ layerBudget n terminal.length

namespace LowerSurvivorReplayAccount
variable {n : Nat} [NeZero n] {hn : 1 < n} {Q : Placement n}
  {H : List (EffectiveEvent n)} {terminal : List (UpperFusionTree n)} {lowerCost : Nat}

def word (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) : List Letter :=
  a.replayWord ++ a.lowerFinish ++ a.upperFinish

theorem actual_run (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) :
    runLogged n hn (seed n) a.word = some (Q, H) := by
  simp [word, runLogged_append, a.prefix_run, a.lower_finish_run, a.upper_finish_run]

theorem length_eq (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) :
    a.word.length = lowerCost + a.schedule.cost + a.lowerFinish.length +
      a.upperFinish.length := by
  simp [word, a.prefix_length, Nat.add_assoc]

/-- A path retaining the exact final lower configuration needs no extra
lower alignment cost. -/
theorem retained_length_eq (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost)
    (retained : a.lowerFinish = []) :
    a.word.length = lowerCost + a.schedule.cost + a.upperFinish.length := by
  simpa only [retained, List.length_nil, Nat.add_zero] using a.length_eq

/-- The exact retained-lower split also bounds the true same-observation
minimum; the witness being compared is this account's actual physical word. -/
theorem retained_historyDistance_le
    (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost)
    (retained : a.lowerFinish = [])
    (attain : ∃ word, runLogged n hn (seed n) word = some (Q, H)) :
    historyDistance n hn Q H attain ≤
      lowerCost + a.schedule.cost + a.upperFinish.length := by
  have bound : historyDistance n hn Q H attain ≤ a.word.length :=
    minimumWordLength_le _ attain a.actual_run
  rwa [a.retained_length_eq retained] at bound

theorem leaf_count (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) :
    (forestLeaves terminal).length = logTransferCount H :=
  (a.trace.toPath.complete_leaves (by simp [forestLeaves])).length_eq.trans List.length_range

theorem terminal_rank (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) :
    terminal.length = layerRank Q true := by
  simpa only [layerRank, forestPackets, List.length_map] using a.trace.target_cycle.perm.length_eq

/-- Lower alignment leaves every upper packet at its reserved physical site. -/
theorem reserved_afterLower (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost) :
    UpperReservedReplay a.afterLower a.finalCursor (logTransferCount H) terminal
      terminal (forestLeaves terminal) a.site := by
  apply a.reserved.congr_upper
  intro atom q
  have hpacket := congrArg (fun slots : List (Finset (Fin n)) => slots[q.val]?)
    a.afterLower_upper
  simp [layerSlots, q.isLt] at hpacket
  rw [← mem_packetAt, ← mem_packetAt, hpacket]

/-- A nonempty upper event history leaves a live root at upper port zero,
even after independently aligning the surviving lower layer. -/
theorem upper_port_nonempty (a : LowerSurvivorReplayAccount n hn Q H terminal lowerCost)
    (positive : 0 < upperCursorEventCount H) :
    (packetAt a.afterLower true 0).Nonempty := by
  obtain ⟨T, ht, ha⟩ := a.schedule.final_cursor_anchor positive
  have hp := a.reserved_afterLower.packet_at_anchor ht
  rw [← ha] at hp
  simp only [sub_self, zsite_zero] at hp
  exact hp.symm ▸ a.reserved.packet_nonempty T ht

end LowerSurvivorReplayAccount

/-- Use the original annotated trace for the upper forest and the chosen
packed lower path for its exact ordered lower sublog. Lower cyclic
determinism permits independent literal alignment after the last event. -/
theorem packed_forest_replay_with_lower_survivors_of_trace
    {n : Nat} [NeZero n] (hn : 1 < n)
    {Q : Placement n} {H : List (EffectiveEvent n)} {terminal : List (UpperFusionTree n)}
    {c : LowerConfiguration n} {cost : Nat}
    (word : List Letter) (run : runLogged n hn (seed n) word = some (Q, H))
    (trace : UpperForestTrace (seed n) 0 [] H Q (logTransferCount H) terminal)
    (lower : PackedLowerPath n hn (lowerExtractionSeed n) (packedLowerLog H) c cost) :
    Nonempty (LowerSurvivorReplayAccount n hn Q H terminal cost) := by
  have ht := singleton_transfer_count_le n hn run
  have complete := trace.toPath.complete_leaves (by simp [forestLeaves])
  have capacity : (forestLeaves terminal).length ≤ n := by
    simpa only [complete.length_eq, List.length_range] using ht
  let site := reservationSite (show 0 < n by omega) (forestLeaves terminal) capacity
  have state := upperReserved_seed_of_forestPath (show 0 < n by omega) (site 0)
    trace.toPath capacity
  obtain ⟨R, cf, replay, schedule, hp, stateR, _, hl, _⟩ :=
    trace.toPath.packed_forest_cursor_replay state (lowerConfiguration_seed n) lower
  have lowerCycle := (runLogged_cyclicEventPath n hn replay hp).lower_target_compatible
    (runLogged_cyclicEventPath n hn word run) (List.IsRotated.refl _)
  have upperCycle := (stateR.forest_packet_cycle hn).symm.trans trace.target_cycle
  obtain ⟨S, finishLower, hLowerRun, hLowerSlots, hStillUpper, hLowerCost⟩ :=
    layer_silent_short n hn R Q false lowerCycle
  have hSUpper : cyclicSignature S true = cyclicSignature R true :=
    congrArg (stripEmpty ∅) (hStillUpper true (by decide))
  obtain ⟨T, finishUpper, hUpperRun, hUpperSlots, hStillLower, hUpperCost⟩ :=
    layer_silent_short n hn S Q true (by rw [hSUpper]; exact upperCycle)
  have hT : T = Q := layerSlots_ext (fun layer => by
    cases layer with
    | false => exact (hStillLower false (by decide)).trans hLowerSlots
    | true => exact hUpperSlots)
  subst T
  refine ⟨⟨trace, site, state.frame.site_index, cf, schedule, R, S, replay,
    finishLower, finishUpper, hp, hLowerRun, hStillUpper true (by decide),
    hLowerSlots, stateR, hUpperRun, hl, ?_, ?_⟩⟩
  · simpa only [layerRank, lowerCycle.perm.length_eq] using hLowerCost
  · have hr : layerRank S true = terminal.length := by
      change (cyclicSignature S true).length = terminal.length
      rw [hSUpper]
      simpa only [forestPackets, List.length_map] using
        (stateR.forest_packet_cycle hn).perm.length_eq.symm
    simpa only [hr] using hUpperCost

/-- Exact lower configurations fix every lower physical packet. -/
theorem layerSlots_lower_eq_of_configuration_eq {n : Nat} {P Q : Placement n}
    (same : lowerConfiguration P = lowerConfiguration Q) :
    layerSlots P false = layerSlots Q false := by
  unfold layerSlots
  congr 1
  funext q
  ext atom
  rw [mem_packetAt, mem_packetAt, ← lowerConfiguration_eq_some,
    ← lowerConfiguration_eq_some, same]

/-- When the chosen lower path already ends at the original literal lower
configuration, no lower terminal routing is needed. Only the upper finish
remains in the physical length ledger. -/
theorem packed_forest_replay_retaining_lower_of_trace
    {n : Nat} [NeZero n] (hn : 1 < n)
    {Q : Placement n} {H : List (EffectiveEvent n)} {terminal : List (UpperFusionTree n)}
    {cost : Nat} (word : List Letter)
    (run : runLogged n hn (seed n) word = some (Q, H))
    (trace : UpperForestTrace (seed n) 0 [] H Q (logTransferCount H) terminal)
    (lower : PackedLowerPath n hn (lowerExtractionSeed n) (packedLowerLog H)
      (lowerConfiguration Q) cost) :
    ∃ a : LowerSurvivorReplayAccount n hn Q H terminal cost,
      a.lowerFinish = [] := by
  have ht := singleton_transfer_count_le n hn run
  have complete := trace.toPath.complete_leaves (by simp [forestLeaves])
  have capacity : (forestLeaves terminal).length ≤ n := by
    simpa only [complete.length_eq, List.length_range] using ht
  let site := reservationSite (show 0 < n by omega) (forestLeaves terminal) capacity
  have state := upperReserved_seed_of_forestPath (show 0 < n by omega) (site 0)
    trace.toPath capacity
  obtain ⟨R, cf, replay, schedule, hp, stateR, lowerR, hl, _⟩ :=
    trace.toPath.packed_forest_cursor_replay state (lowerConfiguration_seed n) lower
  have lowerSlots := layerSlots_lower_eq_of_configuration_eq lowerR
  have upperCycle := (stateR.forest_packet_cycle hn).symm.trans trace.target_cycle
  obtain ⟨T, finishUpper, hUpperRun, hUpperSlots, hStillLower, hUpperCost⟩ :=
    layer_silent_short n hn R Q true upperCycle
  have hT : T = Q := layerSlots_ext (fun layer => by
    cases layer with
    | false => exact (hStillLower false (by decide)).trans lowerSlots
    | true => exact hUpperSlots)
  subst T
  have hr : layerRank R true = terminal.length := by
    simpa only [layerRank, forestPackets, List.length_map] using
      (stateR.forest_packet_cycle hn).perm.length_eq.symm
  refine ⟨⟨trace, site, state.frame.site_index, cf, schedule, R, R, replay,
    [], finishUpper, hp, rfl, rfl, lowerSlots, stateR, hUpperRun, hl, ?_, ?_⟩, rfl⟩
  · simp
  · simpa only [hr] using hUpperCost

/-- Replay an actual observation using a packed lower path of minimum cost.
The minimum fixes its event list while allowing any final lower coordinates. -/
theorem runLogged_lower_survivor_replay
    {n : Nat} [NeZero n] (hn : 1 < n)
    {Q : Placement n} {H : List (EffectiveEvent n)}
    (word : List Letter) (run : runLogged n hn (seed n) word = some (Q, H)) :
    ∃ terminal, Nonempty (LowerSurvivorReplayAccount n hn Q H terminal
      (packedLowerPrefixCost n hn (packedLowerLog H))) := by
  obtain ⟨finalCount, terminal, trace, _, _⟩ := singleton_run_ordered_forest hn run
  have ht := trace.toPath.transfer_count
  simp only [Nat.zero_add] at ht
  subst finalCount
  obtain ⟨d, path⟩ := runLogged_packedLowerPrefixCost_attained word run
  exact ⟨terminal, packed_forest_replay_with_lower_survivors_of_trace hn word run trace path⟩

/-- Choose the least-cost lower path with both the original ordered lower
event log and its original literal final lower configuration. The complete
physical replay retains that configuration without a lower finishing word. -/
theorem runLogged_retained_lower_replay
    {n : Nat} [NeZero n] (hn : 1 < n)
    {Q : Placement n} {H : List (EffectiveEvent n)}
    (word : List Letter) (run : runLogged n hn (seed n) word = some (Q, H)) :
    ∃ terminal, ∃ a : LowerSurvivorReplayAccount n hn Q H terminal
      (packedLowerRetainedCost n hn (packedLowerLog H) (lowerConfiguration Q)),
      a.lowerFinish = [] := by
  obtain ⟨finalCount, terminal, trace, _, _⟩ := singleton_run_ordered_forest hn run
  have ht := trace.toPath.transfer_count
  simp only [Nat.zero_add] at ht
  subst finalCount
  exact ⟨terminal, packed_forest_replay_retaining_lower_of_trace hn word run trace
    (runLogged_packedLowerRetainedCost_attained word run)⟩

/-- Same-log history cost with an independently attained lower minimum,
the original lower literal endpoint, and a separately exposed upper finish. -/
theorem runLogged_retained_lower_historyDistance
    {n : Nat} [NeZero n] (hn : 1 < n)
    {Q : Placement n} {H : List (EffectiveEvent n)}
    (word : List Letter) (run : runLogged n hn (seed n) word = some (Q, H)) :
    ∃ terminal, ∃ a : LowerSurvivorReplayAccount n hn Q H terminal
      (packedLowerRetainedCost n hn (packedLowerLog H) (lowerConfiguration Q)),
      a.lowerFinish = [] ∧
      historyDistance n hn Q H ⟨word, run⟩ ≤
        packedLowerRetainedCost n hn (packedLowerLog H) (lowerConfiguration Q) +
          a.schedule.cost + a.upperFinish.length := by
  obtain ⟨terminal, a, retained⟩ := runLogged_retained_lower_replay hn word run
  exact ⟨terminal, a, retained, a.retained_historyDistance_le retained ⟨word, run⟩⟩

end RSR2History
