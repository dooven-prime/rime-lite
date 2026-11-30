import RSR2History.PackedLowerFusionElimination

/-!
Two minimum lower preparation costs for a prescribed event prefix, allowing
surviving lower packets. `packedLowerPrefixCost` allows arbitrary final lower
coordinates; `packedLowerRetainedCost` fixes the exact terminal lower
configuration. Actual same-log physical replay remains a separate obligation.

The amortized bound uses an auxiliary completion by whole-packet deletions.
These extra events are used only to compare auxiliary minima; truncation
recovers precisely the original event log before physical replay.
Its survivor credit applies to the flexible prefix minimum, not automatically
to the retained-endpoint minimum.
-/

namespace RSR2History
open RSR2.Parametric

/-- Split a packed path at an exact event prefix, retaining the cost ledger. -/
theorem PackedLowerPath.split_event_prefix {n : Nat} {hn : 1 < n}
    {c d : LowerConfiguration n} {A B : List (EffectiveEvent n)} {cost : Nat}
    (path : PackedLowerPath n hn c (A ++ B) d cost) :
    ∃ mid first rest,
      PackedLowerPath n hn c A mid first ∧
      PackedLowerPath n hn mid B d rest ∧ cost = first + rest := by
  induction A generalizing c cost with
  | nil => exact ⟨c, 0, cost, .prepare (.refl c), path, by omega⟩
  | cons a A ih =>
      obtain ⟨pre, next, prep, charge, rem, hp, he, ht, hc⟩ :=
        path.split_first_event a (A ++ B) (by simp)
      obtain ⟨mid, first, rest, hfirst, hrest, hcost⟩ := ih ht
      refine ⟨mid, prep + charge + first, rest, ?_, hrest, by omega⟩
      simpa only [List.nil_append, List.singleton_append] using
        ((PackedLowerPath.prepare hp).trans (.event he)).trans hfirst

/-- The physical packet count of an auxiliary lower configuration. -/
noncomputable def lowerConfigurationPacketCount (n : Nat) (hn : 1 < n)
    (c : LowerConfiguration n) : Nat :=
  lowerPacketCount (lowerPlacement n hn c)

@[simp] theorem lowerConfigurationPacketCount_configuration {n : Nat}
    (hn : 1 < n) (P : Placement n) :
    lowerConfigurationPacketCount n hn (lowerConfiguration P) = lowerPacketCount P := by
  classical
  unfold lowerConfigurationPacketCount lowerPacketCount
  apply List.countP_congr
  intro q _
  simp only [decide_eq_true_eq, ← packetAt_nonempty, ← lowerPacket_configuration,
    lowerConfiguration_lowerPlacement]

private theorem LowerExtractionPath.packetCount_of_no_deletions {n : Nat} {hn : 1 < n}
    {c d : LowerConfiguration n} {cost : Nat}
    (path : LowerExtractionPath n hn c [] d cost) :
    lowerConfigurationPacketCount n hn d = lowerConfigurationPacketCount n hn c := by
  obtain ⟨Q, word, hrun, hQ, _⟩ := path.silent_lower_word rfl
    (lowerPlacement n hn c) (lowerConfiguration_lowerPlacement n hn c)
  have hrank := runLogged_lower_packet_balance n hn word hrun
  rw [← hQ, lowerConfigurationPacketCount_configuration]
  simpa [logLayerFusionCount, logTransferCount, lowerConfigurationPacketCount] using hrank

private theorem lowerConfigurationPacketCount_extract {n : Nat} {hn : 1 < n}
    (c : LowerConfiguration n) (occupied : (lowerPacket c (site0 n (by omega))).Nonempty) :
    lowerConfigurationPacketCount n hn
      (lowerErasePacket c (lowerPacket c (site0 n (by omega)))) + 1 =
      lowerConfigurationPacketCount n hn c := by
  let P := lowerPlacement n hn c
  have hconf : lowerConfiguration P = c := lowerConfiguration_lowerPlacement n hn c
  have hpacket : packetAt P false (site0 n (by omega)) =
      lowerPacket c (site0 n (by omega)) := by
    rw [← lowerPacket_configuration, hconf]
  have hsource : occupiedAt P false (site0 n (by omega)) :=
    (packetAt_nonempty _ _ _).mp (hpacket.symm ▸ occupied)
  have hafter := lowerConfiguration_liftPacket P hn
  rw [hconf, hpacket] at hafter
  rw [← hafter, lowerConfigurationPacketCount_configuration]
  exact liftPacket_lowerPacketCount n (by omega) P hsource

@[simp] private theorem lowerConfigurationPacketCount_empty {n : Nat} {hn : 1 < n} :
    lowerConfigurationPacketCount n hn (lowerExtractionEmpty n) = 0 := by
  classical
  have hempty (q : Fin n) : ¬ occupiedAt (lowerPlacement n hn (lowerExtractionEmpty n))
      false q := by
    rintro ⟨a, ha⟩
    simp [packet, lowerPlacement, lowerExtractionEmpty] at ha
  simp [lowerConfigurationPacketCount, lowerPacketCount, hempty]

private theorem packedLower_complete_list {n : Nat} {hn : 1 < n}
    (c : LowerConfiguration n) (atoms : List (Fin n)) :
    ∃ d H cost, PackedLowerPath n hn c H d cost ∧
      logFusionCount H = 0 ∧ lowerConfigurationPacketCount n hn d + logTransferCount H =
        lowerConfigurationPacketCount n hn c ∧ ∀ a ∈ atoms, d a = none := by
  induction atoms generalizing c with
  | nil => exact ⟨c, [], 0, .prepare (.refl c), rfl, by simp [logTransferCount], by simp⟩
  | cons a atoms ih =>
      cases hq : c a with
      | none =>
          obtain ⟨d, H, cost, hp, hf, hcount, ha⟩ := ih c
          refine ⟨d, H, cost, hp, hf, hcount, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hp.absent hq
          · exact ha b hb
      | some q =>
          let turns : Nat := if q.val = 0 then 0 else n - q.val
          have hturns : nextMany n (by omega) q turns = site0 n (by omega) := by
            apply Fin.ext
            simp only [nextMany_val]
            by_cases hzero : q.val = 0
            · simp [turns, hzero, site0]
            · have hsum : q.val + (n - q.val) = n := by omega
              simp [turns, hzero, hsum, site0]
          let rotated := lowerRotateMany n hn c turns
          let packet := lowerPacket rotated (site0 n (by omega))
          have hat : rotated a = some (site0 n (by omega)) := by
            simpa only [hturns] using lowerRotateMany_apply c turns a q hq
          have hmem : a ∈ packet := by simp [packet, lowerPacket, hat]
          have hnonempty : packet.Nonempty := ⟨a, hmem⟩
          let erased := lowerErasePacket rotated packet
          have hprepare : LowerExtractionPath n hn c [] rotated turns := lowerRotateMany_path c turns
          have first : PackedLowerPath n hn c [.transfer packet] erased turns := by
            simpa only [List.nil_append, Nat.add_zero] using
              (PackedLowerPath.prepare hprepare).trans (.event (.extract rotated hnonempty))
          obtain ⟨d, H, cost, hp, hf, hcount, ha⟩ := ih erased
          refine ⟨d, [.transfer packet] ++ H, turns + cost, first.trans hp, ?_, ?_, ?_⟩
          · simpa [logFusionCount] using hf
          · have hcut := lowerConfigurationPacketCount_extract (hn := hn) rotated hnonempty
            have hsame := hprepare.packetCount_of_no_deletions
            rw [logTransferCount_append, show logTransferCount [.transfer packet] = 1 from rfl]
            change lowerConfigurationPacketCount n hn erased + 1 =
              lowerConfigurationPacketCount n hn rotated at hcut
            omega
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · apply hp.absent
              simp [erased, lowerErasePacket, hmem]
            · exact ha b hb

/-- Every lower configuration admits a fusion-free auxiliary completion.
The added deletions are not part of the original physical observation. -/
theorem packedLower_complete_without_fusions {n : Nat} {hn : 1 < n}
    (c : LowerConfiguration n) :
    ∃ H cost, PackedLowerPath n hn c H (lowerExtractionEmpty n) cost ∧
      logFusionCount H = 0 ∧ logTransferCount H = lowerConfigurationPacketCount n hn c := by
  obtain ⟨d, H, cost, hp, hf, hcount, ha⟩ :=
    packedLower_complete_list (hn := hn) c (List.finRange n)
  have hd : d = lowerExtractionEmpty n := by
    funext a
    exact ha a (List.mem_finRange a)
  exact ⟨H, cost, hd ▸ hp, hf, by simpa [hd] using hcount⟩

/-- Minimum preparation cost for the exact lower event log, with an arbitrary
surviving lower endpoint. Attainment requires feasibility explicitly. -/
noncomputable def packedLowerPrefixCost (n : Nat) (hn : 1 < n)
    (H : List (EffectiveEvent n)) : Nat :=
  sInf {cost | ∃ d, PackedLowerPath n hn (lowerExtractionSeed n) H d cost}

theorem packedLowerPrefixCost_le {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)} {d : LowerConfiguration n} {cost : Nat}
    (path : PackedLowerPath n hn (lowerExtractionSeed n) H d cost) :
    packedLowerPrefixCost n hn H ≤ cost := Nat.sInf_le ⟨d, path⟩

theorem packedLowerPrefixCost_attained {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)}
    (feasible : ∃ d cost, PackedLowerPath n hn (lowerExtractionSeed n) H d cost) :
    ∃ d, PackedLowerPath n hn (lowerExtractionSeed n) H d
      (packedLowerPrefixCost n hn H) := by
  exact Nat.sInf_mem (show {cost | ∃ d,
    PackedLowerPath n hn (lowerExtractionSeed n) H d cost}.Nonempty by
      obtain ⟨d, cost, hp⟩ := feasible
      exact ⟨cost, d, hp⟩)

/-- Actual successful execution supplies feasibility, including histories
whose lower terminal layer is nonempty. -/
theorem runLogged_packedLowerPrefixCost_attained {n : Nat} {hn : 1 < n}
    {Q : Placement n} {H : List (EffectiveEvent n)} (word : List Letter)
    (run : runLogged n hn (seed n) word = some (Q, H)) :
    ∃ d, PackedLowerPath n hn (lowerExtractionSeed n) (packedLowerLog H) d
      (packedLowerPrefixCost n hn (packedLowerLog H)) := by
  obtain ⟨cost, hp, _⟩ := runLogged_packedLower_projection word run
  apply packedLowerPrefixCost_attained
  exact ⟨lowerConfiguration Q, cost, by simpa using hp⟩

theorem runLogged_packedLowerPrefixCost_le_lowerLetters {n : Nat} {hn : 1 < n}
    {Q : Placement n} {H : List (EffectiveEvent n)} (word : List Letter)
    (run : runLogged n hn (seed n) word = some (Q, H)) :
    packedLowerPrefixCost n hn (packedLowerLog H) ≤
      word.count (.p false) + word.count (.d false) := by
  obtain ⟨cost, hp, hc⟩ := runLogged_packedLower_projection word run
  exact (packedLowerPrefixCost_le (by simpa using hp)).trans hc

/-- The retained-endpoint minimum fixes the literal lower configuration. Unlike
the prefix minimum it therefore requires no additional lower terminal routing. -/
noncomputable def packedLowerRetainedCost (n : Nat) (hn : 1 < n)
    (H : List (EffectiveEvent n)) (L : LowerConfiguration n) : Nat :=
  sInf {cost | PackedLowerPath n hn (lowerExtractionSeed n) H L cost}

theorem packedLowerRetainedCost_le {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)} {L : LowerConfiguration n} {cost : Nat}
    (path : PackedLowerPath n hn (lowerExtractionSeed n) H L cost) :
    packedLowerRetainedCost n hn H L ≤ cost := Nat.sInf_le path

theorem packedLowerRetainedCost_attained {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)} {L : LowerConfiguration n}
    (feasible : ∃ cost, PackedLowerPath n hn (lowerExtractionSeed n) H L cost) :
    PackedLowerPath n hn (lowerExtractionSeed n) H L
      (packedLowerRetainedCost n hn H L) :=
  Nat.sInf_mem feasible

theorem packedLowerPrefixCost_le_retainedCost {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)} {L : LowerConfiguration n}
    (feasible : ∃ cost, PackedLowerPath n hn (lowerExtractionSeed n) H L cost) :
    packedLowerPrefixCost n hn H ≤ packedLowerRetainedCost n hn H L :=
  packedLowerPrefixCost_le (packedLowerRetainedCost_attained feasible)

/-- The original successful execution gives feasibility for its exact retained
lower placement, without any empty-layer assumption. -/
theorem runLogged_packedLowerRetainedCost_attained {n : Nat} {hn : 1 < n}
    {Q : Placement n} {H : List (EffectiveEvent n)} (word : List Letter)
    (run : runLogged n hn (seed n) word = some (Q, H)) :
    PackedLowerPath n hn (lowerExtractionSeed n) (packedLowerLog H)
      (lowerConfiguration Q)
      (packedLowerRetainedCost n hn (packedLowerLog H) (lowerConfiguration Q)) := by
  obtain ⟨cost, hp, _⟩ := runLogged_packedLower_projection word run
  exact packedLowerRetainedCost_attained ⟨cost, by simpa using hp⟩

theorem runLogged_packedLowerRetainedCost_le_lowerLetters {n : Nat} {hn : 1 < n}
    {Q : Placement n} {H : List (EffectiveEvent n)} (word : List Letter)
    (run : runLogged n hn (seed n) word = some (Q, H)) :
    packedLowerRetainedCost n hn (packedLowerLog H) (lowerConfiguration Q) ≤
      word.count (.p false) + word.count (.d false) := by
  obtain ⟨cost, hp, hc⟩ := runLogged_packedLower_projection word run
  exact (packedLowerRetainedCost_le (by simpa using hp)).trans hc

private noncomputable def packedPortOccupied (n : Nat) (hn : 1 < n)
    (c : LowerConfiguration n) : Nat := by
  classical
  exact if (lowerPacket c (site0 n (by omega))).Nonempty then 1 else 0

private theorem packedPortOccupied_le_one {n : Nat} {hn : 1 < n}
    (c : LowerConfiguration n) : packedPortOccupied n hn c ≤ 1 := by
  unfold packedPortOccupied
  split <;> omega

private theorem PackedLowerPath.port_budget {n : Nat} {hn : 1 < n}
    {c d : LowerConfiguration n} {H : List (EffectiveEvent n)} {cost : Nat}
    (path : PackedLowerPath n hn c H d cost) :
    logTransferCount H + packedPortOccupied n hn d ≤ cost + packedPortOccupied n hn c := by
  classical
  induction path with
  | @prepare c d cost prep =>
      by_cases hc : cost = 0
      · obtain ⟨Q, word, hrun, hQ, _, hlen, _⟩ := prep.silent_lower_word rfl
          (lowerPlacement n hn c) (lowerConfiguration_lowerPlacement n hn c)
        have hw : word = [] := List.length_eq_zero_iff.mp (hlen.trans hc)
        have hQP : Q = lowerPlacement n hn c := by simpa [hw, runLogged] using hrun.symm
        have he : d = c := hQ.symm.trans (by simp [hQP])
        simp [logTransferCount, hc, he]
      · have hd := packedPortOccupied_le_one (hn := hn) d
        simp only [logTransferCount, List.map_nil, List.sum_nil, Nat.zero_add]
        omega
  | @event c d e cost step =>
      cases step with
      | fusion left right =>
          have hafter := packedPortOccupied_le_one (hn := hn) (lowerSlide n hn c)
          simp only [logTransferCount, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.zero_add]
          omega
      | extract occupied =>
          have hbefore : packedPortOccupied n hn c = 1 := by simp [packedPortOccupied, occupied]
          have hafter : packedPortOccupied n hn
              (lowerErasePacket c (lowerPacket c (site0 n (by omega)))) = 0 := by
            have hempty : ¬ (lowerPacket (lowerErasePacket c (lowerPacket c (site0 n (by omega))))
                (site0 n (by omega))).Nonempty := by
              rintro ⟨a, ha⟩
              have ha' : lowerErasePacket c (lowerPacket c (site0 n (by omega))) a =
                  some (site0 n (by omega)) := (Finset.mem_filter.mp ha).2
              by_cases hmem : a ∈ lowerPacket c (site0 n (by omega))
              · have hnone : lowerErasePacket c (lowerPacket c (site0 n (by omega))) a = none :=
                  by simp [lowerErasePacket, hmem]
                rw [hnone] at ha'
                contradiction
              · have hsome : c a = some (site0 n (by omega)) := by
                  simpa [lowerErasePacket, hmem] using ha'
                exact hmem (by simp [lowerPacket, hsome])
            simp [packedPortOccupied, hempty]
          simp [logTransferCount, hbefore, hafter]
  | trans first last ihFirst ihLast =>
      rw [logTransferCount_append]
      omega

/-- Fusion elimination also controls arbitrary lower event prefixes. A virtual
fusion-free completion permits application of the empty-endpoint theorem;
each added transfer after the first needs its own port refill, leaving a
credit of the retained packet count minus one on truncation. -/
theorem packedLowerPrefixCost_add_survivor_credit_le {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)} {d : LowerConfiguration n} {cost : Nat}
    (path : PackedLowerPath n hn (lowerExtractionSeed n) H d cost) :
    packedLowerPrefixCost n hn H + (lowerConfigurationPacketCount n hn d - 1) ≤
      maxLowerExtractionCost n hn + (2 * n - 1) * logFusionCount H := by
  obtain ⟨K, rest, tail, hf, hv⟩ := packedLower_complete_without_fusions (hn := hn) d
  have full := path.trans tail
  have best := packedLowerCost_attained ⟨cost + rest, full⟩
  obtain ⟨mid, first, last, hp, hs, hc⟩ := best.split_event_prefix
  have hmin := packedLowerPrefixCost_le hp
  have hcredit := hs.port_budget
  have hone := packedPortOccupied_le_one (hn := hn) mid
  have hbound := packedLowerCost_le_max_add_fusions full
  simp only [logFusionCount_append, hf, Nat.add_zero] at hbound
  omega

theorem packedLowerPrefixCost_le_max_add_fusions {n : Nat} {hn : 1 < n}
    {H : List (EffectiveEvent n)} {d : LowerConfiguration n} {cost : Nat}
    (path : PackedLowerPath n hn (lowerExtractionSeed n) H d cost) :
    packedLowerPrefixCost n hn H ≤
      maxLowerExtractionCost n hn + (2 * n - 1) * logFusionCount H :=
  (Nat.le_add_right _ _).trans (packedLowerPrefixCost_add_survivor_credit_le path)

end RSR2History
