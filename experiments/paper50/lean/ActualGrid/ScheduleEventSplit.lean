import ActualGrid.FixedWitnessSchedule

/-!
# Schedule event splitting

The deletion list is the canonical index for an XLVIII contraction schedule.
This file extracts the current `MarkedCircle` immediately before a prescribed
deletion block, together with the remaining schedule.  The construction is
structural and does not introduce a second execution semantics.
-/

namespace ComposableWitnessGeometry.ScheduleEventSplit

open FusionLogEnumeration HistoryContextAlgebra RegisteredAbsorptionChains
open ComposableWitnessGeometry.FixedWitnessSchedule

variable {α : Type*} [DecidableEq α]

variable {n : ℕ}

def fixedWitnessPrefixBeforeSentinel
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) : List (ZMod n) :=
  (variablePrefix π hn ++ (sentinelSuffix hn).take j.val).map
    (fun edge => (edge.val : ZMod n))

def fixedWitnessSuffixAfterSentinel
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) : List (ZMod n) :=
  ((sentinelSuffix hn).drop (j.val + 1)).map
    (fun edge => (edge.val : ZMod n))

theorem sentinelSuffix_splitAt
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) :
    sentinelSuffix hn =
      (sentinelSuffix hn).take j.val ++ [sentinelBoundary (n := n) j hn] ++
        (sentinelSuffix hn).drop (j.val + 1) := by
  have hlt : j.val < (sentinelSuffix hn).length := by
    simpa [sentinelSuffix, sentinelCount] using j.isLt
  have htake : (sentinelSuffix hn).take j.val ++ [sentinelBoundary (n := n) j hn] =
      (sentinelSuffix hn).take (j.val + 1) := by
    simpa [sentinelSuffix, sentinelBoundary] using
      (List.take_concat_get' (sentinelSuffix hn) j.val hlt)
  calc
    sentinelSuffix hn = (sentinelSuffix hn).take (j.val + 1) ++
        (sentinelSuffix hn).drop (j.val + 1) :=
      (List.take_append_drop (j.val + 1) (sentinelSuffix hn)).symm
    _ = (sentinelSuffix hn).take j.val ++ [sentinelBoundary (n := n) j hn] ++
        (sentinelSuffix hn).drop (j.val + 1) := by rw [← htake]

private theorem fin_cast_val_eq {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a.val = b.val := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
  exact hv

theorem fixedWitness_prefix_mem_iff
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n)
    (e : Fin n) :
    (e.val : ZMod n) ∈
        (fixedWitnessPrefixBeforeSentinel π j hn).toFinset ↔
      (Even e.val ∧ e.val < n - 1) ∨
        (Odd e.val ∧ e.val < 2 * j.val + 1) := by
  constructor
  · intro hmem
    rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with
      ⟨edge, hedge, heq⟩
    have hval : edge.val = e.val := fin_cast_val_eq heq
    rcases List.mem_append.mp hedge with hvar | hsent
    · left
      have hvar' := (FixedWitnessSchedule.mem_variablePrefix_iff π hn).mp hvar
      exact ⟨hval ▸ hvar'.1, by rw [← hval]; exact hvar'.2⟩
    · right
      obtain ⟨q, hq, hget⟩ :=
        (List.mem_take_iff_getElem.mp hsent)
      have hq_lt : q < j.val := by
        exact lt_of_lt_of_le hq (Nat.min_le_left _ _)
      have hget' : 2 * q + 1 = edge.val := by
        have hgetVal := congrArg Fin.val hget
        simpa [sentinelSuffix, sentinelBoundary] using hgetVal
      refine ⟨⟨q, by omega⟩, ?_⟩
      rw [← hval, ← hget']
      omega
  · intro hmem
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    rcases hmem with hvar | hsent
    · obtain ⟨hEven, hOrdinary⟩ := hvar
      have hvar' := (FixedWitnessSchedule.mem_variablePrefix_iff π hn).mpr
        ⟨hEven, hOrdinary⟩
      exact ⟨e, List.mem_append_left _ hvar', rfl⟩
    · rcases hsent.1 with ⟨q, hq⟩
      have hq_lt : q < j.val := by omega
      have hqBound : q < sentinelCount (n := n) := by
        exact lt_trans hq_lt j.isLt
      let qi : Fin (sentinelCount (n := n)) := ⟨q, hqBound⟩
      have htake : sentinelBoundary qi hn ∈ (sentinelSuffix hn).take j.val := by
        apply (List.mem_take_iff_getElem).mpr
        have hqLen : q < (sentinelSuffix hn).length := by
          simpa [sentinelSuffix] using hqBound
        refine ⟨q, lt_min hq_lt hqLen, ?_⟩
        simp [sentinelSuffix, sentinelBoundary, qi]
      refine ⟨sentinelBoundary qi hn,
        List.mem_append_right _ htake, ?_⟩
      apply congrArg (fun x : Fin n => (x.val : ZMod n))
      apply Fin.ext
      have hq' : e.val = 2 * q + 1 := hq
      simp only [sentinelBoundary, qi]
      omega

variable [NeZero n]

theorem fixedWitness_sentinel_liveBoundary_iff
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n)
    {C : MarkedCircle (ZMod n)}
    (hbound : C.boundaries = (singletonCircle n).boundaries \
      (fixedWitnessPrefixBeforeSentinel π j hn).toFinset)
    (e : Fin n) :
    (e.val : ZMod n) ∈ C.boundaries ↔
      e.val = n - 1 ∨
        (Odd e.val ∧ 2 * j.val + 1 ≤ e.val ∧ e.val < n - 1) := by
  rw [hbound, Finset.mem_sdiff]
  constructor
  · intro h
    by_cases hsurvivor : e.val = n - 1
    · exact Or.inl hsurvivor
    · right
      have hnotPrefix := h.2
      have hnotEven : ¬ Even e.val := by
        intro heven
        apply hnotPrefix
        exact (fixedWitness_prefix_mem_iff π j hn e).2
          (Or.inl ⟨heven, by omega⟩)
      have hodd : Odd e.val := (Nat.not_even_iff_odd.mp hnotEven)
      have hge : 2 * j.val + 1 ≤ e.val := by
        by_contra hlt
        apply hnotPrefix
        exact (fixedWitness_prefix_mem_iff π j hn e).2
          (Or.inr ⟨hodd, by omega⟩)
      exact ⟨hodd, hge, by omega⟩
  · intro h
    refine ⟨ActualSurvivorCut.singleton_boundary_mem _, ?_⟩
    intro hprefix
    rcases h with hsurvivor | hodd
    · have hp := (fixedWitness_prefix_mem_iff π j hn e).1 hprefix
      rcases hp with hp | hp
      · omega
      · have hj := j.isLt
        dsimp [sentinelCount] at hj
        omega
    · have hp := (fixedWitness_prefix_mem_iff π j hn e).1 hprefix
      rcases hp with hp | hp
      · exact (Nat.not_even_iff_odd.mpr hodd.1) hp.1
      · omega

theorem exists_schedule_prefix_split
    {C : MarkedCircle α} {d : ℕ}
    (path : Schedule C d) (A B : List α)
    (h : path.deletions = A ++ B) :
    ∃ (Cmid : MarkedCircle α) (dmid : ℕ)
      (tail : Schedule Cmid dmid),
      tail.deletions = B ∧
      Cmid.boundaries = C.boundaries \ A.toFinset ∧
      path.records.drop A.length = tail.records := by
  induction A generalizing C d path with
  | nil =>
      refine ⟨C, d, path, ?_, ?_, ?_⟩
      · simpa using h
      · simp
      · simp
  | cons a As ih =>
      cases path with
      | stop C =>
          simp [Schedule.deletions] at h
      | @step C d hr i tail =>
          have hdeletions : C.deleted i hr :: tail.deletions =
              a :: (As ++ B) := by
            simpa only [Schedule.deletions, List.cons_append] using h
          have hhead : C.deleted i hr = a :=
            (List.cons.inj hdeletions).1
          have htail : tail.deletions = As ++ B :=
            (List.cons.inj hdeletions).2
          obtain ⟨Cmid, dmid, tail', hB, hbound, hrecords⟩ := ih tail htail
          refine ⟨Cmid, dmid, tail', hB, ?_, ?_⟩
          · rw [hbound, C.boundaries_contract, hhead]
            rw [List.toFinset_cons, Finset.erase_sdiff_comm,
              Finset.sdiff_insert]
          · simp only [Schedule.records, List.length_cons, List.drop_succ_cons,
              hrecords]

/- The same split while carrying the two semantic invariants used by the
sentinel pullback. The nonempty tail supplies the rank margin needed by the
successor-invariant contraction theorem. -/
theorem exists_schedule_prefix_split_preserving_invariants
    {C : MarkedCircle α} {d : ℕ}
    (path : Schedule C d) (A B : List α)
    (h : path.deletions = A ++ B) (B_nonempty : B ≠ [])
    {labels : Finset α} (next : α → α)
    (inv : MarkedCircle.BoundarySuccessorInvariant labels next C)
    (covers : C.CoversAll) :
    ∃ (Cmid : MarkedCircle α) (dmid : ℕ)
      (tail : Schedule Cmid dmid),
      tail.deletions = B ∧
      Cmid.boundaries = C.boundaries \ A.toFinset ∧
      path.records.drop A.length = tail.records ∧
      tail.terminalCircle = path.terminalCircle ∧
      Cmid.CoversAll ∧
      MarkedCircle.BoundarySuccessorInvariant labels next Cmid := by
  induction A generalizing C d path inv covers with
  | nil =>
      refine ⟨C, d, path, ?_, ?_, ?_, ?_, covers, inv⟩
      · simpa using h
      · simp
      · simp
      · rfl
  | cons a As ih =>
      cases path with
      | stop C =>
          simp [Schedule.deletions] at h
      | @step C d hr i tail =>
          have hdeletions : C.deleted i hr :: tail.deletions =
              a :: (As ++ B) := by
            simpa only [Schedule.deletions, List.cons_append] using h
          have hhead : C.deleted i hr = a :=
            (List.cons.inj hdeletions).1
          have htail : tail.deletions = As ++ B :=
            (List.cons.inj hdeletions).2
          have htail_length : d = (As ++ B).length := by
            have hlen := tail.deletions_length
            rw [htail] at hlen
            simpa using hlen.symm
          have htail_length' : d = As.length + B.length := by
            simpa only [List.length_append] using htail_length
          have hcurrent_rank : 3 ≤ C.rank := by
            have htail_rank := tail.terminalCircle_rank
            have hcontract_rank := C.rank_contract i hr
            have hBlen : 1 ≤ B.length :=
              List.length_pos_iff.mpr B_nonempty
            have hterminal_pos := tail.terminalCircle.rank_pos
            omega
          obtain ⟨Cmid, dmid, tail', hB, hbound, hrecords, hterminal, hcover, hinv⟩ :=
            ih tail htail (inv.contract i hr hcurrent_rank)
              (C.coversAll_contract i hr covers)
          refine ⟨Cmid, dmid, tail', hB, ?_, ?_, ?_, hcover, hinv⟩
          · rw [hbound, C.boundaries_contract, hhead]
            rw [List.toFinset_cons, Finset.erase_sdiff_comm,
              Finset.sdiff_insert]
          · simp only [Schedule.records, List.length_cons, List.drop_succ_cons,
              hrecords]
          · simpa only [Schedule.terminalCircle] using hterminal

theorem exists_event_at_deletion_split
    {C : MarkedCircle α} {d : ℕ}
    (path : Schedule C d) (A : List α) (k : α) (B : List α)
    (h : path.deletions = A ++ [k] ++ B) :
    ∃ (Cmid : MarkedCircle α) (hr : 2 ≤ Cmid.rank)
      (i : Fin Cmid.rank) (tail : Schedule (Cmid.contract i hr) B.length),
      tail.deletions = B ∧
      Cmid.boundaries = C.boundaries \ A.toFinset ∧
      Cmid.deleted i hr = k ∧
      path.records.drop A.length = Cmid.event i hr :: tail.records := by
  obtain ⟨Cmid, dmid, tail0, htail, hbound, hrecords⟩ :=
    exists_schedule_prefix_split path A ([k] ++ B) (by
      simpa [List.append_assoc] using h)
  have htail_length : dmid = ([k] ++ B).length := by
    have hlen := tail0.deletions_length
    rw [htail] at hlen
    simpa using hlen.symm
  cases tail0 with
  | stop Cevent =>
      simp at htail_length htail
  | @step Cevent d hr i tail =>
      have hdeletions :
          FusionLogEnumeration.MarkedCircle.deleted Cmid i hr :: tail.deletions =
            k :: B := by
        simpa only [Schedule.deletions, List.cons_append, List.nil_append] using htail
      have hhead : FusionLogEnumeration.MarkedCircle.deleted Cmid i hr = k :=
        (List.cons.inj hdeletions).1
      have htail' : tail.deletions = B :=
        (List.cons.inj hdeletions).2
      have hlength' : d = B.length := by
        simpa using htail_length
      subst d
      refine ⟨Cmid, hr, i, tail, htail', hbound, hhead, ?_⟩
      rw [hrecords]
      rfl

/-- The selected sentinel in the fixed witness schedule is exposed with its
actual pre-event circle, ordered contraction record, and remaining schedule.
The boundary-set equation is relative to the concrete singleton seed. -/
theorem exists_fixedWitness_sentinel_event
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) :
    ∃ (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length),
      path.deletions = fixedWitnessDeletions π hn ∧
      path.terminalCircle.rank = 1 ∧
      ∃ (Cmid : MarkedCircle (ZMod n)) (hr : 2 ≤ Cmid.rank)
        (i : Fin Cmid.rank)
        (tail : Schedule (Cmid.contract i hr)
          (fixedWitnessSuffixAfterSentinel j hn).length),
        tail.deletions = fixedWitnessSuffixAfterSentinel j hn ∧
        Cmid.boundaries = (singletonCircle n).boundaries \
          (fixedWitnessPrefixBeforeSentinel π j hn).toFinset ∧
        Cmid.deleted i hr = ((sentinelBoundary (n := n) j hn).val : ZMod n) ∧
        path.records.drop (fixedWitnessPrefixBeforeSentinel π j hn).length =
          Cmid.event i hr :: tail.records := by
  obtain ⟨path, hpath, hterminal⟩ := exists_fixedWitnessSchedule π hn
  have hsplit : fixedWitnessDeletions π hn =
      fixedWitnessPrefixBeforeSentinel π j hn ++
        [((sentinelBoundary (n := n) j hn).val : ZMod n)] ++
        fixedWitnessSuffixAfterSentinel j hn := by
    simpa [fixedWitnessDeletions, fixedWitnessEdges,
      fixedWitnessPrefixBeforeSentinel, fixedWitnessSuffixAfterSentinel,
      List.map_append] using
      congrArg (fun edges : List (Fin n) =>
        edges.map (fun edge => (edge.val : ZMod n)))
        (sentinelSuffix_splitAt j hn)
  obtain ⟨Cmid, hr, i, tail, htail, hbound, hdeleted, hrecords⟩ :=
    exists_event_at_deletion_split path
      (fixedWitnessPrefixBeforeSentinel π j hn)
      ((sentinelBoundary (n := n) j hn).val : ZMod n)
      (fixedWitnessSuffixAfterSentinel j hn)
      (by rw [hpath]; exact hsplit)
  exact ⟨path, hpath, hterminal, Cmid, hr, i, tail, htail, hbound,
    hdeleted, hrecords⟩

theorem fixedWitness_sentinel_event_preserving_invariants_on_path
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n)
    (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length)
    (hpath : path.deletions = fixedWitnessDeletions π hn)
    (hterminal : path.terminalCircle.rank = 1) :
    ∃ (Cmid : MarkedCircle (ZMod n)) (hr : 2 ≤ Cmid.rank)
      (i : Fin Cmid.rank)
      (tail : Schedule (Cmid.contract i hr)
        (fixedWitnessSuffixAfterSentinel j hn).length),
      tail.deletions = fixedWitnessSuffixAfterSentinel j hn ∧
      tail.terminalCircle.rank = 1 ∧
      Cmid.boundaries = (singletonCircle n).boundaries \
        (fixedWitnessPrefixBeforeSentinel π j hn).toFinset ∧
      Cmid.CoversAll ∧
      MarkedCircle.BoundarySuccessorInvariant
        (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor Cmid ∧
      Cmid.deleted i hr = ((sentinelBoundary (n := n) j hn).val : ZMod n) ∧
      path.records.drop (fixedWitnessPrefixBeforeSentinel π j hn).length =
        Cmid.event i hr :: tail.records := by
  have hsplit : fixedWitnessDeletions π hn =
      fixedWitnessPrefixBeforeSentinel π j hn ++
        [((sentinelBoundary (n := n) j hn).val : ZMod n)] ++
        fixedWitnessSuffixAfterSentinel j hn := by
    simpa [fixedWitnessDeletions, fixedWitnessEdges,
      fixedWitnessPrefixBeforeSentinel, fixedWitnessSuffixAfterSentinel,
      List.map_append] using
      congrArg (fun edges : List (Fin n) =>
        edges.map (fun edge => (edge.val : ZMod n)))
        (sentinelSuffix_splitAt j hn)
  obtain ⟨Cmid, dmid, tail0, htail, hbound, hrecords, hterminalState, hcover, hinv⟩ :=
    exists_schedule_prefix_split_preserving_invariants path
      (fixedWitnessPrefixBeforeSentinel π j hn)
      ([((sentinelBoundary (n := n) j hn).val : ZMod n)] ++
        fixedWitnessSuffixAfterSentinel j hn)
      (by rw [hpath]; simpa [List.append_assoc] using hsplit) (by simp)
      (singletonCircle n).boundarySuccessor
      (MarkedCircle.boundarySuccessorInvariant_initial (singletonCircle n))
      (ActualSurvivorCut.singletonCircle_coversAll)
  cases tail0 with
  | stop C0 =>
      simp [Schedule.deletions] at htail
  | @step Cmid d hr i tail =>
      have hstep : Cmid.deleted i hr :: tail.deletions =
          ((sentinelBoundary (n := n) j hn).val : ZMod n) ::
            fixedWitnessSuffixAfterSentinel j hn := by
        simpa only [Schedule.deletions, List.cons_append, List.nil_append] using
          htail
      have hdeleted : Cmid.deleted i hr = ((sentinelBoundary (n := n) j hn).val : ZMod n) :=
        (List.cons.inj hstep).1
      have htail' : tail.deletions = fixedWitnessSuffixAfterSentinel j hn :=
        (List.cons.inj hstep).2
      have hrecords' : path.records.drop
          (fixedWitnessPrefixBeforeSentinel π j hn).length =
          Cmid.event i hr :: tail.records := by
        rw [hrecords]
        rfl
      have htailTerminal : tail.terminalCircle.rank = 1 := by
        have hrankEq := congrArg MarkedCircle.rank hterminalState
        simpa only [Schedule.terminalCircle] using hrankEq.trans hterminal
      have hd : d = (fixedWitnessSuffixAfterSentinel j hn).length := by
        have hlen := tail.deletions_length
        rw [htail'] at hlen
        exact hlen.symm
      cases hd
      exact ⟨Cmid, hr, i, tail, htail', htailTerminal,
        hbound, hcover, hinv, hdeleted, hrecords'⟩

theorem exists_fixedWitness_sentinel_event_preserving_invariants
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) :
    ∃ (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length),
      path.deletions = fixedWitnessDeletions π hn ∧
      path.terminalCircle.rank = 1 ∧
      ∃ (Cmid : MarkedCircle (ZMod n)) (hr : 2 ≤ Cmid.rank)
        (i : Fin Cmid.rank)
        (tail : Schedule (Cmid.contract i hr)
          (fixedWitnessSuffixAfterSentinel j hn).length),
        tail.deletions = fixedWitnessSuffixAfterSentinel j hn ∧
        tail.terminalCircle.rank = 1 ∧
        Cmid.boundaries = (singletonCircle n).boundaries \
          (fixedWitnessPrefixBeforeSentinel π j hn).toFinset ∧
        Cmid.CoversAll ∧
        MarkedCircle.BoundarySuccessorInvariant
          (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor Cmid ∧
        Cmid.deleted i hr = ((sentinelBoundary (n := n) j hn).val : ZMod n) ∧
        path.records.drop (fixedWitnessPrefixBeforeSentinel π j hn).length =
          Cmid.event i hr :: tail.records := by
  obtain ⟨path, hpath, hterminal⟩ := exists_fixedWitnessSchedule π hn
  exact ⟨path, hpath, hterminal,
    fixedWitness_sentinel_event_preserving_invariants_on_path π j hn path hpath hterminal⟩

theorem fixedWitness_sentinel_rank
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    (j : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) :
    ∃ C : MarkedCircle (ZMod n),
      C.rank = n - variableCount (n := n) - j.val := by
  obtain ⟨_, _, _, C, hr, i, tail, htail, htailRank, _, _, _, _, _⟩ :=
    exists_fixedWitness_sentinel_event_preserving_invariants π j hn
  have htailRankEq := tail.terminalCircle_rank
  have hcontractRank := C.rank_contract i hr
  rw [htailRank] at htailRankEq
  have htailLen : tail.deletions.length =
      (sentinelCount (n := n) - j.val - 1) := by
    rw [htail]
    simp [fixedWitnessSuffixAfterSentinel, sentinelSuffix, sentinelCount]
    omega
  rw [tail.deletions_length] at htailLen
  refine ⟨C, ?_⟩
  have hcounts : sentinelCount (n := n) + variableCount (n := n) = n - 1 := by
    dsimp [sentinelCount, variableCount]
    omega
  omega

theorem fixedWitness_selected_sentinel_filtered_record_on_path
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val)
    (hn : 4 ≤ n) (M : ZMod n → ZMod n)
    (leftFibresNonempty :
      (sourceFiber M ((variableBoundary (n := n) u hn).val : ZMod n) ∪
        sourceFiber M (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n)).Nonempty)
    (rightFibresNonempty :
      (sourceFiber M ((variableBoundary (n := n) v hn).val : ZMod n) ∪
        sourceFiber M (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n)).Nonempty)
    (image_four_sites : ∀ atom,
      M atom = ((variableBoundary (n := n) u hn).val : ZMod n) ∨
      M atom = (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n) ∨
      M atom = ((variableBoundary (n := n) v hn).val : ZMod n) ∨
      M atom = (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n))
    (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length)
    (hpath : path.deletions = fixedWitnessDeletions π hn)
    (hterminal : path.terminalCircle.rank = 1) :
    ∃ (C : MarkedCircle (ZMod n)) (hr : 2 ≤ C.rank) (i : Fin C.rank),
      C.event i hr ∈ path.records.drop (variablePrefix π hn).length ∧
      C.CoversAll ∧
      MarkedCircle.BoundarySuccessorInvariant
        (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C ∧
      filteredRecord (sourceFiber M) (C.event i hr) =
        some ⟨sourceFiber M ((variableBoundary (n := n) u hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n),
              sourceFiber M ((variableBoundary (n := n) v hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n),
              (sourceFiber M ((variableBoundary (n := n) u hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n)) ∪
              (sourceFiber M ((variableBoundary (n := n) v hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n))⟩ := by
  have hvSmall : v.val < n / 2 := by
    simpa [variableCount] using v.isLt
  have hjSmall : v.val - 1 < (n - 1) / 2 := by omega
  let j : Fin (sentinelCount (n := n)) := ⟨v.val - 1, hjSmall⟩
  obtain ⟨C, hr, i, tail, _, _, hbound, hcover, hinv, hdeleted, hrecords⟩ :=
    fixedWitness_sentinel_event_preserving_invariants_on_path π j hn path hpath hterminal
  let a : Fin n := variableBoundary (n := n) u hn
  let b : Fin n := variableBoundary (n := n) v hn
  let k : Fin n := sentinelBoundary (n := n) j hn
  have hvpos : 1 ≤ v.val := by omega
  have haVal : a.val = 2 * u.val := by simp [a, variableBoundary]
  have hbVal : b.val = 2 * v.val := by simp [b, variableBoundary]
  have hkVal : k.val = 2 * v.val - 1 := by
    simp [k, sentinelBoundary, j]
    omega
  have hsurvivor : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries := by
    apply (fixedWitness_sentinel_liveBoundary_iff π j hn hbound
      ⟨n - 1, by omega⟩).2
    exact Or.inl rfl
  have hsentinel : (k.val : ZMod n) ∈ C.boundaries := by
    apply (fixedWitness_sentinel_liveBoundary_iff π j hn hbound k).2
    right
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨j.val, by simp [k, sentinelBoundary, j]⟩
    · simp [k, sentinelBoundary]
    · exact sentinelBoundary_lt_survivor hn j
  have hlowerDeleted : ∀ edge, edge < k.val →
      (edge : ZMod n) ∉ C.boundaries := by
    intro edge hedge hmem
    let ef : Fin n := ⟨edge, by omega⟩
    have hlive := (fixedWitness_sentinel_liveBoundary_iff π j hn hbound ef).1 hmem
    have hlive' : edge = n - 1 ∨
        (Odd edge ∧ 2 * j.val + 1 ≤ edge ∧ edge < n - 1) := by
      simpa [ef] using hlive
    rcases hlive' with hs | ho
    · omega
    · have hvpos : 1 ≤ v.val := by omega
      have : 2 * v.val - 1 ≤ edge := by
        have hjEq : j.val = v.val - 1 := by rfl
        rw [hjEq] at ho
        omega
      have hedge' : edge < 2 * v.val - 1 := by simpa [hkVal] using hedge
      omega
  have hbPrefix : (b.val : ZMod n) ∈
      (fixedWitnessPrefixBeforeSentinel π j hn).toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    obtain ⟨q, hq⟩ := π.surjective v
    refine ⟨b, ?_, rfl⟩
    have hvarMem : b ∈ variablePrefix π hn := by
      apply List.mem_ofFn.mpr
      refine ⟨q, ?_⟩
      calc
        variableBoundary (π q) hn = variableBoundary v hn := congrArg (fun x =>
          variableBoundary (n := n) x hn) hq
        _ = b := rfl
    exact List.mem_append_left _ hvarMem
  have hrightPairDeleted : (b.val : ZMod n) ∉ C.boundaries := by
    intro hmem
    rw [hbound, Finset.mem_sdiff] at hmem
    exact hmem.2 hbPrefix
  have ha_before_b : a.val + 1 < b.val := by
    rw [haVal, hbVal]
    omega
  have hsentinel_eq : k.val + 1 = b.val := by
    rw [hkVal, hbVal]
    omega
  have hsentinel_ordinary : k.val < n - 1 :=
    sentinelBoundary_lt_survivor hn j
  have hright_range : b.val + 1 < n := by
    rw [hbVal]
    omega
  have hfilter := RankFourSentinelPullback.selected_sentinel_filtered_record
    C hr hn hsurvivor hinv hcover a b k ha_before_b hsentinel_eq
    hsentinel_ordinary hright_range hsentinel hlowerDeleted hrightPairDeleted
    M leftFibresNonempty rightFibresNonempty image_four_sites
  have hchosen : C.deleted (C.boundaryEquiv.symm ⟨k.val, hsentinel⟩) hr = k.val := by
    rw [C.deleted_eq_get]
    exact congrArg Subtype.val (C.boundaryEquiv.apply_symm_apply ⟨k.val, hsentinel⟩)
  have hi : i = C.boundaryEquiv.symm ⟨k.val, hsentinel⟩ :=
    C.deleted_injective hr (hdeleted.trans hchosen.symm)
  have hprefix_length : (variablePrefix π hn).length ≤
      (fixedWitnessPrefixBeforeSentinel π j hn).length := by
    simp [fixedWitnessPrefixBeforeSentinel]
  have hmem : C.event i hr ∈
      path.records.drop (fixedWitnessPrefixBeforeSentinel π j hn).length := by
    rw [hrecords]
    exact List.mem_cons_self
  have hsub := List.drop_sublist_drop_left path.records hprefix_length
  exact ⟨C, hr, i, hsub.subset hmem, hcover, hinv, by
    rw [hi]
    simpa [a, b, k, Finset.union_assoc] using hfilter⟩


theorem fixedWitness_selected_sentinel_filtered_record
    (π : Equiv.Perm (Fin (variableCount (n := n))))
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val)
    (hn : 4 ≤ n) (M : ZMod n → ZMod n)
    (leftFibresNonempty :
      (sourceFiber M ((variableBoundary (n := n) u hn).val : ZMod n) ∪
        sourceFiber M (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n)).Nonempty)
    (rightFibresNonempty :
      (sourceFiber M ((variableBoundary (n := n) v hn).val : ZMod n) ∪
        sourceFiber M (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n)).Nonempty)
    (image_four_sites : ∀ atom,
      M atom = ((variableBoundary (n := n) u hn).val : ZMod n) ∨
      M atom = (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n) ∨
      M atom = ((variableBoundary (n := n) v hn).val : ZMod n) ∨
      M atom = (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n)) :
    ∃ (path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length)
      (C : MarkedCircle (ZMod n)) (hr : 2 ≤ C.rank) (i : Fin C.rank),
      path.deletions = fixedWitnessDeletions π hn ∧
      path.terminalCircle.rank = 1 ∧
      C.CoversAll ∧
      MarkedCircle.BoundarySuccessorInvariant
        (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C ∧
      filteredRecord (sourceFiber M) (C.event i hr) =
        some ⟨sourceFiber M ((variableBoundary (n := n) u hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n),
              sourceFiber M ((variableBoundary (n := n) v hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n),
              (sourceFiber M ((variableBoundary (n := n) u hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) u hn).val + 1 : ℕ) : ZMod n)) ∪
              (sourceFiber M ((variableBoundary (n := n) v hn).val : ZMod n) ∪
                sourceFiber M (((variableBoundary (n := n) v hn).val + 1 : ℕ) : ZMod n))⟩ := by
  obtain ⟨path, hpath, hterminal⟩ := exists_fixedWitnessSchedule π hn
  obtain ⟨C, hr, i, _, hcover, hinv, hfilter⟩ :=
    fixedWitness_selected_sentinel_filtered_record_on_path π huv hn M
      leftFibresNonempty rightFibresNonempty image_four_sites path hpath hterminal
  exact ⟨path, C, hr, i, hpath, hterminal, hcover, hinv, hfilter⟩
end ComposableWitnessGeometry.ScheduleEventSplit

#print axioms ComposableWitnessGeometry.ScheduleEventSplit.exists_event_at_deletion_split
#print axioms ComposableWitnessGeometry.ScheduleEventSplit.exists_fixedWitness_sentinel_event
#print axioms ComposableWitnessGeometry.ScheduleEventSplit.exists_schedule_prefix_split_preserving_invariants
#print axioms ComposableWitnessGeometry.ScheduleEventSplit.fixedWitness_sentinel_liveBoundary_iff
#print axioms ComposableWitnessGeometry.ScheduleEventSplit.exists_fixedWitness_sentinel_event_preserving_invariants
#print axioms ComposableWitnessGeometry.ScheduleEventSplit.fixedWitness_sentinel_rank
#print axioms ComposableWitnessGeometry.ScheduleEventSplit.fixedWitness_selected_sentinel_filtered_record
