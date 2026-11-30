import RSR2History.PackedForestRelativeReplay

/-! The only remaining class that can strictly exceed the delayed maximum:
multiblock endpoints with at least one atom still on the lower ring.  This is
a finite-maximum reduction, not a cost bound for that remaining class. -/

namespace RSR2History
open RSR2.Parametric AllRTransfer

/-- The lower-survivor multiblock class of actual joint observations. -/
def IsLowerSurvivorMulti {n : Nat} {hn : 1 < n}
    (o : AttainableObservation n hn) : Prop :=
  2 ≤ (unorderedPacketBlocks n o.val.1).card ∧
    ∃ a, (o.val.1 a).1 = false

noncomputable def lowerSurvivorMultiObservations (n : Nat) (hn : 1 < n) :
    Finset (AttainableObservation n hn) := by
  classical
  exact Finset.univ.filter IsLowerSurvivorMulti

@[simp] theorem mem_lowerSurvivorMultiObservations
    (o : AttainableObservation n hn) :
    o ∈ lowerSurvivorMultiObservations n hn ↔ IsLowerSurvivorMulti o := by
  classical
  simp [lowerSurvivorMultiObservations]

/-- This class is nonempty: the seed itself has `n` singleton blocks and
lower survivors. No convention for the maximum of an empty class is needed. -/
theorem lowerSurvivorMultiObservations_nonempty (n : Nat) (hn : 1 < n) :
    (lowerSurvivorMultiObservations n hn).Nonempty := by
  let o : AttainableObservation n hn :=
    ⟨(seed n, []), ⟨[], rfl⟩⟩
  refine ⟨o, (mem_lowerSurvivorMultiObservations o).mpr ⟨?_, ?_⟩⟩
  · change 2 ≤ (unorderedPacketBlocks n (seed n)).card
    rw [unorderedPacketBlocks_card_eq_totalPacketCount, seed_totalPacketCount]
    omega
  · exact ⟨⟨0, by omega⟩, rfl⟩

/-- Maximum total premium over multiblock endpoints with lower survivors. -/
noncomputable def lowerSurvivorMultiTotalPremiumMaximum (n : Nat) (hn : 1 < n) : Nat :=
  (lowerSurvivorMultiObservations n hn).sup (totalObservationPremium n hn)

theorem lowerSurvivorMultiTotalPremiumMaximum_attained (n : Nat) (hn : 1 < n) :
    ∃ o : AttainableObservation n hn, IsLowerSurvivorMulti o ∧
      totalObservationPremium n hn o = lowerSurvivorMultiTotalPremiumMaximum n hn := by
  obtain ⟨o, ho, he⟩ := Finset.exists_mem_eq_sup
    (lowerSurvivorMultiObservations n hn)
    (lowerSurvivorMultiObservations_nonempty n hn) (totalObservationPremium n hn)
  exact ⟨o, (mem_lowerSurvivorMultiObservations o).mp ho, he.symm⟩

theorem lowerSurvivorMultiTotalPremiumMaximum_le_global (n : Nat) (hn : 1 < n) :
    lowerSurvivorMultiTotalPremiumMaximum n hn ≤ globalTotalObservationPremium n hn := by
  exact Finset.sup_le fun o _ => totalObservationPremium_le_global n hn o

/-- All other classes are already dominated by a delayed-chain witness.
Lower-survivor observations can still tie that witness. -/
theorem globalTotalObservationPremium_eq_max_lowerSurvivorMulti
    {n : Nat} [NeZero n] (hn : 3 ≤ n) :
    globalTotalObservationPremium n (by omega) =
      max (delayedChainTotalPremiumMaximum n hn)
        (lowerSurvivorMultiTotalPremiumMaximum n (by omega)) := by
  have hn2 : 1 < n := by omega
  apply le_antisymm
  · apply Finset.sup_le
    intro o _
    by_cases hle : totalObservationPremium n hn2 o ≤
        delayedChainTotalPremiumMaximum n hn
    · exact hle.trans (le_max_left _ _)
    · have hm : o ∈ lowerSurvivorMultiObservations n hn2 :=
        (mem_lowerSurvivorMultiObservations o).mpr
          (delayed_counterexample_has_lower_survivor hn o (by omega))
      exact (Finset.le_sup (f := totalObservationPremium n hn2) hm).trans (le_max_right _ _)
  · exact max_le (delayedChainTotalPremiumMaximum_le_global hn)
      (lowerSurvivorMultiTotalPremiumMaximum_le_global n (by omega))

theorem globalTotalObservationPremium_eq_delayed_iff_lowerSurvivorMulti_le
    {n : Nat} [NeZero n] (hn : 3 ≤ n) :
    globalTotalObservationPremium n (by omega) = delayedChainTotalPremiumMaximum n hn ↔
      lowerSurvivorMultiTotalPremiumMaximum n (by omega) ≤
        delayedChainTotalPremiumMaximum n hn := by
  rw [globalTotalObservationPremium_eq_max_lowerSurvivorMulti hn]
  exact max_eq_left_iff

/-- The layer event counts are determined by transfer count and final ranks,
also when the lower ring is not emptied. -/
theorem singleton_layer_fusion_counts (n : Nat) (hn : 1 < n)
    {word : List Letter} {Q : Placement n} {H : List (EffectiveEvent n)}
    (run : runLogged n hn (seed n) word = some (Q, H)) :
    logLayerFusionCount false H = n - logTransferCount H - lowerPacketCount Q ∧
      logLayerFusionCount true H = logTransferCount H - upperPacketCount Q ∧
      (unorderedPacketBlocks n Q).card = lowerPacketCount Q + upperPacketCount Q := by
  have hl := runLogged_lower_packet_balance n hn word run
  have hf := (runLogged_resource_balance n hn word run).1
  rw [seed_lowerPacketCount] at hl
  rw [seed_totalPacketCount, logFusionCount_layer_split] at hf
  rw [unorderedPacketBlocks_card_eq_totalPacketCount]
  unfold totalPacketCount at hf ⊢
  omega

end RSR2History
