import FusionLogEn.RankLayerUnique
import FusionLogEn.FullRankDistance

/-! # A single equality criterion for every rank layer -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogReplay

variable {n : ℕ} [NeZero n]

/-- Canonical maximum-distance witness in each nonempty rank layer. -/
def rankLayerWitness (n s : ℕ) [NeZero n] : List Letter :=
  if s = 1 then farWord n
  else if s = n then pWord (n - 1)
  else packedCarrierWord n (n - s)

/-- The canonical witness has the rank indexing its layer. -/
theorem rankLayerWitness_rank (hn : 3 ≤ n) (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    packetRank (run (allRSelectedPair n) (singletonExecution n)
      (rankLayerWitness n s)).placed = s := by
  by_cases hone : s = 1
  · have hlog : completeFusionLog (allRSelectedPair n) (singletonExecution n)
        (farWord n) = (farLog n).take (n - 1) := by
      rw [(farWord_realizes hn).log_eq]
      exact (List.take_of_length_le (farLog_length hn).le).symm
    have hr := packetRank_of_farLog_prefix hn (allRSelectedPair n)
      (farWord n) (n - 1) (by omega) hlog
    rw [rankLayerWitness, if_pos hone, hr]
    omega
  · by_cases hfull : s = n
    · rw [rankLayerWitness, if_neg hone, if_pos hfull, fullRank_pWord hn, hfull]
    · have hj : 1 ≤ n - s := by omega
      have hjn : n - s + 2 ≤ n := by omega
      have hspec := packedCarrierWord_spec hn (n - s) hj (by omega)
      have rank := packetRank_of_farLog_prefix hn (allRSelectedPair n)
        (rankLayerWitness n s) (n - s) (by omega) (by
          simpa [rankLayerWitness, hone, hfull] using hspec.1)
      rw [rank]
      omega

/-- In every rank layer, the unique maximum-distance joint object is the
canonical far-prefix object, with the full-rank rotation and rank-one far
object as boundary cases. -/
theorem joint_rank_layer_unique_attainer (hn : 3 ≤ n) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s ≤ n) (word : List Letter)
    (hrank : packetRank (run (allRSelectedPair n) (singletonExecution n) word).placed = s) :
    SameJointObject (allRSelectedPair n) word (rankLayerWitness n s) ↔
      ∀ representative, SameJointObject (allRSelectedPair n) representative word →
        (if s = n then n - 1 else M n s) ≤ representative.length := by
  by_cases hone : s = 1
  · have hM : M n 1 = R n := by
      unfold M
      norm_num
    have htarget : rankLayerWitness n s = farWord n := by
      simp [rankLayerWitness, hone]
    have hbudget : (if s = n then n - 1 else M n s) = R n := by
      rw [if_neg (show s ≠ n by omega), hone, hM]
    rw [htarget, hbudget]
    have hsame : SameJointObject (allRSelectedPair n) word (farWord n) ↔
        RealizesFar (n := n) word := by
      have target := farWord_realizes (n := n) hn
      constructor
      · intro h
        exact ⟨h.1.trans target.log_eq, h.2.trans target.endpoint_eq⟩
      · intro h
        exact ⟨h.log_eq.trans target.log_eq.symm,
          h.endpoint_eq.trans target.endpoint_eq.symm⟩
    rw [hsame]
    rw [joint_radius_unique_attainer hn word]
    constructor
    · intro lower representative same
      exact lower representative same.1 same.2
    · intro lower representative logEq endpointEq
      exact lower representative ⟨logEq, endpointEq⟩
  · by_cases hfull : s = n
    · have htarget : rankLayerWitness n s = pWord (n - 1) := by
        have hn1 : n ≠ 1 := by omega
        simp [rankLayerWitness, hfull, hn1]
      have hbudget : (if s = n then n - 1 else M n s) = n - 1 := by
        simp [hfull]
      rw [htarget, hbudget]
      have hrank' : packetRank (run (allRSelectedPair n)
          (singletonExecution n) word).placed = n := by omega
      exact fullRank_joint_unique_attainer hn (allRSelectedPair n) word hrank'
    · have hinter := joint_intermediate_rank_unique_attainer hn s (by omega) (by omega)
        word hrank
      have htarget : rankLayerWitness n s = packedCarrierWord n (n - s) := by
        simp [rankLayerWitness, hone, hfull]
      have hbudget : (if s = n then n - 1 else M n s) = M n s := by
        simp [hfull]
      rw [htarget, hbudget]
      exact hinter

end FusionLogEn
