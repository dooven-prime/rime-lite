import RSR2History.LowerSurvivorDominance
import RSR2History.PartitionSlackExtrema

namespace RSR2History

/-- The minimum signed slack for the existing natural-budget interface. -/
theorem minimumPartitionSlack_exact {n : Nat} [NeZero n] (hn : 3 ≤ n) (B : Nat) :
    minimumPartitionSlack n (by omega) B =
      (B : Int) - ((5*n*(n-1)/2 + maxLowerExtractionCost n (by omega) - n + 2 : Nat) : Int) := by
  rw [minimumPartitionSlack_eq, globalTotalObservationPremium_exact hn]

/-- Allow an arbitrary integer budget, without truncating the slack. -/
theorem signedPartitionSlack_isLeast {n : Nat} [NeZero n] (hn : 3 ≤ n) (B : Int) :
    IsLeast (Set.range fun π : AttainablePartition n (by omega) =>
      B - (partitionTotalPremiumMaximum n (by omega) π : Int))
      (B - ((5*n*(n-1)/2 + maxLowerExtractionCost n (by omega) - n + 2 : Nat) : Int)) := by
  rw [← globalTotalObservationPremium_exact hn]
  constructor
  · obtain ⟨π, hπ⟩ := globalTotalObservationPremium_partition_attained n (by omega)
    exact ⟨π, congrArg (fun k : Nat => B - (k : Int)) hπ⟩
  · rintro _ ⟨π, rfl⟩
    have hπ := partitionTotalPremiumMaximum_le_global n (by omega) π
    change B - (globalTotalObservationPremium n (by omega) : Int) ≤
      B - (partitionTotalPremiumMaximum n (by omega) π : Int)
    omega

end RSR2History
