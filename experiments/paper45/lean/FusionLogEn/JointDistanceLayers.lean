import FusionLogEn.JointRadiusCompression

/-! # The second distinct distance of the joint space -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogReplay

variable {n : ℕ} [NeZero n]

/-- Equality of the complete ordered event log and literal endpoint from
the singleton seed. -/
def SameJointObject (F : Finset (ZMod n)) (u v : List Letter) : Prop :=
  completeFusionLog F (singletonExecution n) u = completeFusionLog F (singletonExecution n) v ∧
    (run F (singletonExecution n) u).placed = (run F (singletonExecution n) v).placed

private theorem leftOne_near_minimum (hn : 3 ≤ n) :
    IsLeast {k | ∃ w, RealizesCarrierChain (1 : ZMod n) ((n - 2 : ℕ) : ZMod n) w ∧
      w.length = k} (R n - 1) := by
  have hcost : (-(1 : ZMod n)).val + (allRBody n).length +
      (((n - 2 : ℕ) : ZMod n)).val = R n - 1 := by
    have hR : (allRBody n).length + 2 * (n - 1) = R n := allRBody_two_tails_eq_R hn
    rw [neg_one_val (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  obtain ⟨lower, w, realizes, length⟩ :=
    carrier_chain_exact_distance hn (1 : ZMod n) ((n - 2 : ℕ) : ZMod n)
  exact ⟨⟨w, realizes, length.trans hcost⟩, fun k ⟨v, hv, hk⟩ =>
    hcost ▸ hk ▸ lower v hv⟩

private theorem leftTwo_near_minimum (hn : 3 ≤ n) :
    IsLeast {k | ∃ w, RealizesCarrierChain (2 : ZMod n) ((n - 1 : ℕ) : ZMod n) w ∧
      w.length = k} (R n - 1) := by
  have site : (((n - 2 : ℕ) : ZMod n)) = -(2 : ZMod n) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, ZMod.natCast_self]
    ring
  have hcost : (-(2 : ZMod n)).val + (allRBody n).length +
      (((n - 1 : ℕ) : ZMod n)).val = R n - 1 := by
    have hR : (allRBody n).length + 2 * (n - 1) = R n := allRBody_two_tails_eq_R hn
    rw [← site, ZMod.val_natCast_of_lt (by omega : n - 2 < n),
      ZMod.val_natCast_of_lt (by omega : n - 1 < n)]
    omega
  obtain ⟨lower, w, realizes, length⟩ :=
    carrier_chain_exact_distance hn (2 : ZMod n) ((n - 1 : ℕ) : ZMod n)
  exact ⟨⟨w, realizes, length.trans hcost⟩, fun k ⟨v, hv, hk⟩ =>
    hcost ▸ hk ▸ lower v hv⟩

/-- The two second-layer targets place the full packet at different sites. -/
theorem near_endpoints_ne (hn : 3 ≤ n) :
    endpointAt ((n - 2 : ℕ) : ZMod n) ≠ endpointAt ((n - 1 : ℕ) : ZMod n) := by
  have distinct : ((n - 2 : ℕ) : ZMod n) ≠ ((n - 1 : ℕ) : ZMod n) := by
    intro eq
    have vals := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at vals
    omega
  intro eq
  have atSite := congrFun eq ((n - 2 : ℕ) : ZMod n)
  simp [endpointAt, distinct] at atSite

/-- Realizing words for the two displayed carrier chains have different
literal endpoints, and both chains have minimum length R - 1. -/
theorem two_distinct_joint_objects_at_R_sub_one (hn : 3 ≤ n) :
    ∃ u v : List Letter,
      ¬ SameJointObject (allRSelectedPair n) u v ∧
      IsLeast {k | ∃ w, SameJointObject (allRSelectedPair n) w u ∧ w.length = k} (R n - 1) ∧
      IsLeast {k | ∃ w, SameJointObject (allRSelectedPair n) w v ∧ w.length = k} (R n - 1) := by
  have h₁ := leftOne_near_minimum hn
  have h₂ := leftTwo_near_minimum hn
  obtain ⟨u, hu, huLen⟩ := h₁.1
  obtain ⟨v, hv, hvLen⟩ := h₂.1
  refine ⟨u, v, ?_, ⟨⟨u, ⟨rfl, rfl⟩, huLen⟩, ?_⟩, ⟨⟨v, ⟨rfl, rfl⟩, hvLen⟩, ?_⟩⟩
  · intro same
    exact near_endpoints_ne hn (hu.endpoint_eq.symm.trans (same.2.trans hv.endpoint_eq))
  · intro k
    rintro ⟨w, same, length⟩
    exact h₁.2 ⟨w, ⟨same.1.trans hu.log_eq, same.2.trans hu.endpoint_eq⟩, length⟩
  · intro k
    rintro ⟨w, same, length⟩
    exact h₂.2 ⟨w, ⟨same.1.trans hv.log_eq, same.2.trans hv.endpoint_eq⟩, length⟩

/-- The largest minimum distance strictly below the joint radius is R - 1. -/
theorem second_distinct_joint_distance (hn : 3 ≤ n) :
    IsGreatest
      {d | d < R n ∧ ∃ word : List Letter,
        IsLeast {k | ∃ representative,
          SameJointObject (allRSelectedPair n) representative word ∧
            representative.length = k} d}
      (R n - 1) := by
  obtain ⟨word, _, _, exactCost, _⟩ := two_distinct_joint_objects_at_R_sub_one hn
  have hR : 0 < R n := by
    have h : (allRBody n).length + 2 * (n - 1) = R n := allRBody_two_tails_eq_R hn
    omega
  exact ⟨⟨by omega, word, exactCost⟩, fun _ h => by have := h.1; omega⟩

/-- A distance deficit of at most `k` bounds the triangular number of the
terminal rank by `k + 1`, including at full rank. -/
theorem rank_triangular_bound_of_joint_deficit (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (k : ℕ)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    packetRank (run F (singletonExecution n) word).placed *
        (packetRank (run F (singletonExecution n) word).placed + 1) / 2 ≤ k + 1 := by
  let rank := packetRank (run F (singletonExecution n) word).placed
  have ordered := run_ordered F (singletonExecution n) word (by omega) singletonExecution_ordered
  have bounded : rank ≤ n := packetRank_le_sites _
    (sourceOrdered_uniquePackets _ ordered)
  obtain ⟨representative, log, endpoint, cost⟩ :=
    joint_representative_le_rank_bound hn F word
  have hcost := lower representative ⟨log, endpoint⟩
  change representative.length ≤ if rank = n then n - 1 else M n rank at cost
  change rank * (rank + 1) / 2 ≤ k + 1
  by_cases full : rank = n
  · rw [if_pos full] at cost
    rw [full]
    have hRlower : n * (n + 1) / 2 + (n - 2) ≤ R n := by
      unfold R
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2
      calc
        (n * (n + 1) / 2 + (n - 2)) * 2
            ≤ n * (n + 1) + (n - 2) * 2 := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
        _ ≤ n * (n + 1) + ((n - 2) * 2) * (n + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
        _ = (3 * n - 4) * (n + 1) := by
          rw [← Nat.add_mul]
          congr 1
          omega
    omega
  · rw [if_neg full] at cost
    have htriR : rank * (rank + 1) / 2 ≤ R n := by
      unfold R
      exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have hM : M n rank + rank * (rank + 1) / 2 = R n + 1 := by
      unfold M
      exact Nat.sub_add_cancel (by omega)
    omega

/-- A reachable object whose minimum distance is at least R - 1 has rank one. -/
theorem rank_one_of_joint_distance_ge_R_sub_one (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - 1 ≤ representative.length) :
    packetRank (run F (singletonExecution n) word).placed = 1 := by
  let rank := packetRank (run F (singletonExecution n) word).placed
  have htri : rank * (rank + 1) / 2 ≤ 2 :=
    rank_triangular_bound_of_joint_deficit hn F word 1 lower
  have rankPos : 1 ≤ rank := by
    have ordered := run_ordered F (singletonExecution n) word (by omega) singletonExecution_ordered
    change 1 ≤ (packetSet (run F (singletonExecution n) word).placed).card
    rw [packetSet_eq_placedBlocks _ ordered]
    exact sourceOrdered_blocks_card_pos _ ordered
  change rank = 1
  by_contra hne
  have productGe : 6 ≤ rank * (rank + 1) :=
    Nat.mul_le_mul (by omega : 2 ≤ rank) (by omega : 3 ≤ rank + 1)
  omega

end FusionLogEn
