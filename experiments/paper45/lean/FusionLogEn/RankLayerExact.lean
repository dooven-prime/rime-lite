import FusionLogEn.CarrierPrefixDefectBound
import FusionLogEn.CarrierPrefixRotationBound
import FusionLogEn.FullRankDistance
import FusionLogEn.PackedCarrierWitness

/-! # Attainment of the rank-sensitive joint distance bound -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogReplay

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem packed_rotation_cost_eq (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    (n - 1) + n * (j - 1) + (n - j) * (n - 1) = n * n - (n - j) - 1 := by
  rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_sub_left_distrib, mul_one]
  have hsum : n * j + (n - j) * n = n * n := by
    rw [mul_comm (n - j) n, ← Nat.mul_add, Nat.add_sub_of_le (by omega : j ≤ n)]
  have hn_le : n ≤ n * j := Nat.le_mul_of_pos_right _ hj
  have hs_le : n - j ≤ (n - j) * n := Nat.le_mul_of_pos_right _ (by omega)
  omega

omit [NeZero n] in
/-- The separate rotation and pull requirements add up to the rank budget. -/
theorem packed_cost_eq (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    (n - 1) + n * (j - 1) + (n - j) * (n - 1) +
      (j * (j + 1) / 2 + j * (n - j - 1)) = M n (n - j) := by
  let s := n - j
  have hs : 1 ≤ s := by omega
  have hsn : s + 1 ≤ n := by omega
  have hjEq : n - s = j := by omega
  have hcost := RadiusArith.total_identity n s hs hsn
  rw [hjEq] at hcost
  have half (a : ℕ) : a * (a + 1) / 2 * 2 = a * (a + 1) := by
    have h := (Nat.even_mul_pred_self (a + 1)).two_dvd
    rw [Nat.add_sub_cancel, Nat.mul_comm] at h
    simpa only [Nat.mul_comm 2] using Nat.mul_div_cancel' h
  have hjHalf := half j
  have hsHalf := half s
  rw [Nat.mul_comm (s - 1) j] at hcost
  change (n - 1) + n * (j - 1) + s * (n - 1) +
    (j * (j + 1) / 2 + j * (s - 1)) = M n s
  unfold M
  rw [R_eq_twoR_div]
  omega

/-- A literal endpoint from a singleton execution determines every atom site. -/
private theorem forwardMapRun_eq_of_placed_eq (hn : 2 ≤ n)
    (F : Finset (ZMod n)) {u v : List Letter}
    (h : (run F (singletonExecution n) u).placed = (run F (singletonExecution n) v).placed) :
    forwardMapRun (fun x : ZMod n => x) u = forwardMapRun (fun x : ZMod n => x) v := by
  let fu := fun a : ZMod n => (liftedAtomMap n u a.val : ZMod n)
  let fv := fun a : ZMod n => (liftedAtomMap n v a.val : ZMod n)
  have hplaced : placementOfMap fu = placementOfMap fv :=
    (run_singleton_placed_eq_liftedMap hn F u).symm.trans
      (h.trans (run_singleton_placed_eq_liftedMap hn F v))
  funext a
  rw [← liftedAtomPosition_cast, ← liftedAtomPosition_cast]
  change fu a = fv a
  have ha : a ∈ sourceFiber fu (fu a) := (mem_sourceFiber _ _ _).mpr rfl
  have hs : placementOfMap fu (fu a) = some (sourceFiber fu (fu a)) :=
    (placementOfMap_some_iff _ _ _).mpr ⟨rfl, ⟨a, ha⟩⟩
  rw [hplaced] at hs
  have hfiber := (placementOfMap_some_iff _ _ _).mp hs
  rw [← hfiber.1] at ha
  exact ((mem_sourceFiber _ _ _).mp ha).symm

/-- The exact log count determines the terminal rank of a far-log prefix. -/
theorem packetRank_of_farLog_prefix (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) (j : ℕ) (hj : j < n)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j) :
    packetRank (run F (singletonExecution n) word).placed = n - j := by
  have ledger := packetRank_run_ledger F (singletonExecution n) word hn singletonExecution_ordered
  rw [← completeFusionLog_eq_eventTrace, hlog, singleton_packetRank, List.length_take,
    farLog_length hn, Nat.min_eq_left (by omega : j ≤ n - 1)] at ledger
  omega

/-- The actual far-log prefix and packed endpoint force both letter counts. -/
theorem farLog_prefix_packed_letter_bounds (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (j : ℕ)
    (hj : 1 ≤ j) (hjn : j + 2 ≤ n)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) = (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n)) :
    n * n - (n - j) - 1 ≤ word.count .p ∧
      j * (j + 1) / 2 + j * (n - j - 1) ≤ word.count .d := by
  obtain ⟨pre, post, hword, _, hlogPre, _, hright, _⟩ :=
    farLog_take_indexed_fusion hn F word j (j - 1) (by omega) (by omega) hlog
  rw [Nat.sub_add_cancel hj] at hlogPre
  have hbudget := farLog_take_p_count_lower_bound hn F (pre ++ [.d]) j hj (by omega) hlogPre
  have htake : word.take pre.length = pre := by simp [hword]
  have htakeNext : word.take (pre.length + 1) = pre ++ [.d] := by
    simp [hword, List.take_append, List.take_of_length_le]
  have hletter : word[pre.length]? = some .d := by simp [hword]
  have hport : forwardMapRun (fun x : ZMod n => x) (word.take pre.length)
      ((j : ZMod n) + 1) = 1 := by
    rw [htake]
    have hcast : (((j : ℤ) + 1 : ℤ) : ZMod n) = (j : ZMod n) + 1 := by push_cast; rfl
    have hparent : (run F (singletonExecution n) pre).placed 1 =
        some {(((j : ℤ) + 1 : ℤ) : ZMod n)} := by
      simpa [show j - 1 + 2 = j + 1 by omega, Nat.cast_add] using hright
    rw [← hcast, ← liftedAtomPosition_intCast]
    exact liftedAtomPosition_intCast_of_mem_placed (by omega) F pre _ _ _ hparent
      (Finset.mem_singleton_self _)
  have htail := packed_endpoint_rotation_bound word j pre.length hj hjn hfirst hpacked
    (by simp [hword]) hletter hport
  rw [htakeNext] at htail
  have htotal := (Nat.add_le_add_right hbudget _).trans htail
  rw [packed_rotation_cost_eq j hj (by omega)] at htotal
  exact ⟨htotal, farLog_prefix_count_d_lower_bound hn F word j hjn hlog hfirst hpacked⟩

/-- Every representative of the packed target pays the full rank budget. -/
theorem farLog_prefix_packed_length_lower_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (j : ℕ)
    (hj : 1 ≤ j) (hjn : j + 2 ≤ n)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) = (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n)) :
    M n (n - j) ≤ word.length := by
  obtain ⟨hp, hd⟩ := farLog_prefix_packed_letter_bounds hn F word j hj hjn hlog hfirst hpacked
  have hcost := packed_cost_eq (n := n) j hj (by omega)
  rw [packed_rotation_cost_eq j hj (by omega)] at hcost
  exact hcost ▸ (count_p_add_count_d word ▸ Nat.add_le_add hp hd)

/-- The packed carrier-prefix object attains the rank-sensitive bound.
The minimizing representative preserves both the chronological log and
the literal endpoint of the constructed witness. -/
theorem packedCarrierWord_exact_distance (hn : 3 ≤ n) (j : ℕ)
    (hj : 1 ≤ j) (hjn : j + 2 ≤ n) :
    IsLeast {k | ∃ word : List Letter,
      SameJointObject (allRSelectedPair n) word (packedCarrierWord n j) ∧ word.length = k}
      (M n (n - j)) := by
  let F := allRSelectedPair n
  let witness := packedCarrierWord n j
  have hspec := packedCarrierWord_spec hn j hj (by omega)
  have hrank := packetRank_of_farLog_prefix hn F witness j (by omega) hspec.1
  have hsites := packedCarrierWord_atom_sites hn j hj (by omega)
  have lower : ∀ word, SameJointObject F word witness → M n (n - j) ≤ word.length := by
    intro word same
    have hmap := forwardMapRun_eq_of_placed_eq (by omega) F same.2
    exact farLog_prefix_packed_length_lower_bound hn F word j hj hjn
      (same.1.trans hspec.1) (by rw [hmap]; exact hsites.1)
      (by rw [hmap]; exact hsites.2)
  obtain ⟨word, hlog, hplaced, hcost⟩ := joint_representative_le_rank_bound hn F witness
  change word.length ≤ if packetRank (run F (singletonExecution n) witness).placed = n
    then n - 1 else M n (packetRank (run F (singletonExecution n) witness).placed) at hcost
  rw [hrank, if_neg (by omega)] at hcost
  have same : SameJointObject F word witness := ⟨hlog, hplaced⟩
  exact ⟨⟨word, same, le_antisymm hcost (lower word same)⟩, fun _ ⟨v, hv, hvlen⟩ =>
    hvlen ▸ lower v hv⟩

/-- The intermediate-rank budget is the least uniform representative bound
for reachable joint objects of that rank. -/
theorem joint_intermediate_rank_exact (hn : 3 ≤ n) (s : ℕ) (hs : 2 ≤ s) (hsn : s < n) :
    IsLeast {B : ℕ | ∀ word : List Letter,
      packetRank (run (allRSelectedPair n) (singletonExecution n) word).placed = s →
      ∃ representative, SameJointObject (allRSelectedPair n) representative word ∧
        representative.length ≤ B} (M n s) := by
  let F := allRSelectedPair n
  refine ⟨?_, ?_⟩
  · intro word hrank
    obtain ⟨representative, hlog, hplaced, hcost⟩ :=
      joint_representative_le_rank_bound hn F word
    change representative.length ≤ if
      packetRank (run F (singletonExecution n) word).placed = n then n - 1
      else M n (packetRank (run F (singletonExecution n) word).placed) at hcost
    rw [hrank, if_neg hsn.ne] at hcost
    exact ⟨representative, ⟨hlog, hplaced⟩, hcost⟩
  · intro B hB
    let j := n - s
    have hj : 1 ≤ j := by omega
    have hjn : j + 2 ≤ n := by omega
    have hsj : n - j = s := by omega
    let word := packedCarrierWord n j
    have hspec := packedCarrierWord_spec hn j hj (by omega)
    have hrank := packetRank_of_farLog_prefix hn F word j (by omega) hspec.1
    obtain ⟨representative, same, hcost⟩ := hB word (hrank.trans hsj)
    have lower := (packedCarrierWord_exact_distance hn j hj hjn).2
      ⟨representative, same, rfl⟩
    rw [hsj] at lower
    exact lower.trans hcost

/-- The least uniform representative bound on every nonempty rank layer. -/
theorem joint_rank_radius_exact (hn : 3 ≤ n) (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    IsLeast {B : ℕ | ∀ word : List Letter,
      packetRank (run (allRSelectedPair n) (singletonExecution n) word).placed = s →
      ∃ representative, SameJointObject (allRSelectedPair n) representative word ∧
        representative.length ≤ B} (if s = n then n - 1 else M n s) := by
  by_cases full : s = n
  · subst s
    simpa using joint_fullRank_radius_exact hn (allRSelectedPair n)
  rw [if_neg full]
  by_cases one : s = 1
  · subst s
    have hM : M n 1 = R n := by simp [M]
    rw [hM]
    let F := allRSelectedPair n
    refine ⟨?_, ?_⟩
    · intro word _
      obtain ⟨representative, log, placed, length⟩ := joint_representative_le_R hn F word
      exact ⟨representative, ⟨log, placed⟩, length⟩
    · intro B hB
      have far := farWord_realizes (n := n) hn
      have hlog : completeFusionLog F (singletonExecution n) (farWord n) =
          (farLog n).take (n - 1) := by
        rw [far.log_eq, List.take_of_length_le (farLog_length hn).le]
      have rank : packetRank (run F (singletonExecution n) (farWord n)).placed = 1 := by
        rw [packetRank_of_farLog_prefix hn F (farWord n) (n - 1) (by omega) hlog]
        omega
      obtain ⟨word, same, length⟩ := hB (farWord n) rank
      exact (RealizesFar.length_lower_bound hn
        ⟨same.1.trans far.log_eq, same.2.trans far.endpoint_eq⟩).trans length
  · exact joint_intermediate_rank_exact hn s (by omega) (by omega)

omit [NeZero n] in
private theorem M_add_triangular (hn : 3 ≤ n) {s : ℕ} (hsn : s < n) :
    M n s + s * (s + 1) / 2 = R n + 1 := by
  have triangle : s * (s + 1) / 2 ≤ R n := by
    unfold R
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  unfold M
  exact Nat.sub_add_cancel (triangle.trans (Nat.le_succ _))

omit [NeZero n] in
/-- The rank bound is exact by `joint_rank_radius_exact`, so this is the
deficit of the maximizing object at every non-full positive rank. -/
theorem rank_layer_radius_deficit (hn : 3 ≤ n) {s : ℕ} (hsn : s < n) :
    R n - M n s = s * (s + 1) / 2 - 1 := by
  have h := M_add_triangular hn hsn
  omega

omit [NeZero n] in
/-- The exact maxima at successive non-full positive ranks differ by `s + 1`. -/
theorem rank_layer_radius_sub_succ (hn : 3 ≤ n) {s : ℕ} (hsn : s + 1 < n) :
    M n s - M n (s + 1) = s + 1 := by
  have current := M_add_triangular hn (s := s) (by omega)
  have next := M_add_triangular hn hsn
  have step : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
  rw [step] at next
  omega

end FusionLogEn
