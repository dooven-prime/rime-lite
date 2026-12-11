import FusionLogEn.RankLayerClassification
import FusionLogEn.RankOneCarrierDeficit

/-! # Classification of the second and third joint distance layers -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem natCast_sub_eq_neg (k : ℕ) (hk : k ≤ n) :
    ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
  rw [Nat.cast_sub hk]
  simp

private theorem neg_val_eq_n_sub_iff (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (a : ZMod n) :
    (-a).val = n - k ↔ a = (k : ZMod n) := by
  constructor
  · intro h
    have hv : (((-a).val : ℕ) : ZMod n) = -a := ZMod.natCast_zmod_val _
    rw [h, natCast_sub_eq_neg k hkn] at hv
    exact neg_injective hv.symm
  · intro h
    rw [h, ← natCast_sub_eq_neg k hkn, ZMod.val_natCast_of_lt (by omega : n - k < n)]

private theorem val_eq_n_sub_iff (k : ℕ) (hk : 1 ≤ k) (e : ZMod n) :
    e.val = n - k ↔ e = ((n - k : ℕ) : ZMod n) := by
  have hn := ZMod.val_lt e
  have hlt : n - k < n := by omega
  constructor
  · intro h
    apply ZMod.val_injective
    rw [h, ZMod.val_natCast_of_lt hlt]
  · intro h
    rw [h, ZMod.val_natCast_of_lt hlt]

/-- Within the carrier-chain family, the cost expression equals `R n - 1`
exactly at the two complementary near-extremal endpoint choices. -/
theorem carrier_chain_cost_eq_R_sub_one_iff (hn : 3 ≤ n) (a e : ZMod n) :
    (-a).val + (allRBody n).length + e.val = R n - 1 ↔
      (a = 1 ∧ e = ((n - 2 : ℕ) : ZMod n)) ∨
        (a = 2 ∧ e = ((n - 1 : ℕ) : ZMod n)) := by
  have hR : (allRBody n).length + 2 * (n - 1) = R n :=
    allRBody_two_tails_eq_R hn
  have hx := ZMod.val_lt (-a)
  have hy := ZMod.val_lt e
  have hvalues :
      (-a).val + (allRBody n).length + e.val = R n - 1 ↔
        ((-a).val = n - 1 ∧ e.val = n - 2) ∨
        ((-a).val = n - 2 ∧ e.val = n - 1) := by omega
  rw [hvalues, neg_val_eq_n_sub_iff 1 (by omega) (by omega) a,
    neg_val_eq_n_sub_iff 2 (by omega) (by omega) a,
    val_eq_n_sub_iff 2 (by omega) e, val_eq_n_sub_iff 1 (by omega) e]
  norm_num

private theorem carrier_chain_minimum_iff_cost_eq (hn : 3 ≤ n) (a e : ZMod n)
    (distance : ℕ) :
    IsLeast {k | ∃ w, RealizesCarrierChain a e w ∧ w.length = k} distance ↔
      (-a).val + (allRBody n).length + e.val = distance := by
  obtain ⟨lower, canonical, hcanonical, hlength⟩ := carrier_chain_exact_distance hn a e
  constructor
  · intro minimum
    obtain ⟨w, hw, hwLength⟩ := minimum.1
    have hLower := lower w hw
    have hUpper := minimum.2 ⟨canonical, hcanonical, hlength⟩
    omega
  · intro cost
    refine ⟨⟨canonical, hcanonical, hlength.trans cost⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simpa only [cost] using lower v hv

/-- Exact second-layer classification restricted to carrier-chain objects. -/
theorem carrier_chain_minimum_R_sub_one_iff (hn : 3 ≤ n) (a e : ZMod n) :
    IsLeast
      {k | ∃ w, RealizesCarrierChain (n := n) a e w ∧ w.length = k}
      (R n - 1) ↔
      (a = 1 ∧ e = ((n - 2 : ℕ) : ZMod n)) ∨
        (a = 2 ∧ e = ((n - 1 : ℕ) : ZMod n)) := by
  rw [carrier_chain_minimum_iff_cost_eq hn, carrier_chain_cost_eq_R_sub_one_iff hn]

/-- The three phase pairs of carrier chains at distance `R n - 2`.
The starting atom `3 : ZMod n` is zero when `n = 3`. -/
theorem carrier_chain_minimum_R_sub_two_iff (hn : 3 ≤ n) (a e : ZMod n) :
    IsLeast {k | ∃ w, RealizesCarrierChain a e w ∧ w.length = k} (R n - 2) ↔
      (a = 1 ∧ e = ((n - 3 : ℕ) : ZMod n)) ∨
      (a = 2 ∧ e = ((n - 2 : ℕ) : ZMod n)) ∨
      (a = 3 ∧ e = ((n - 1 : ℕ) : ZMod n)) := by
  have hR : (allRBody n).length + 2 * (n - 1) = R n :=
    allRBody_two_tails_eq_R hn
  have hx := ZMod.val_lt (-a)
  have hy := ZMod.val_lt e
  have hvalues :
      (-a).val + (allRBody n).length + e.val = R n - 2 ↔
        ((-a).val = n - 1 ∧ e.val = n - 3) ∨
        ((-a).val = n - 2 ∧ e.val = n - 2) ∨
        ((-a).val = n - 3 ∧ e.val = n - 1) := by omega
  rw [carrier_chain_minimum_iff_cost_eq hn, hvalues,
    neg_val_eq_n_sub_iff 1 (by omega) (by omega) a,
    neg_val_eq_n_sub_iff 2 (by omega) (by omega) a,
    neg_val_eq_n_sub_iff 3 (by omega) (by omega) a,
    val_eq_n_sub_iff 3 (by omega) e, val_eq_n_sub_iff 2 (by omega) e,
    val_eq_n_sub_iff 1 (by omega) e]
  norm_num

/-- If the minimum distance is at least `R n - k`, a rank-one replay
whose first left-parent size deficit is at stage `i` forces `2 * i + 1 ≤ k`. -/
theorem first_size_deficit_le_joint_deficit (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) (k : ℕ) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms) (hlen : ms.length = n - 1)
    (hsize : ∀ l (hl : l < ms.length), ms[l].kU ≤ l + 1)
    (i : ℕ) (hi : i < ms.length)
    (earlier : ∀ l (hl : l < ms.length), l < i → ms[l].kU = l + 1)
    (short : ms[i].kU < i + 1) (finalRot : ℕ) (hfin : finalRot ≤ n - 1)
    (same : SameJointObject F (layoutChainWord 0 ms ++ pWord finalRot) word)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    2 * i + 1 ≤ k := by
  have saved := layoutChain_length_add_first_size_deficit_le hn F chain hlen hsize
    i hi earlier short
  have cost := lower _ same
  rw [List.length_append, pWord_length] at cost
  have upper : (layoutChainWord 0 ms).length + finalRot + (2 * i + 1) ≤ R n := calc
    _ ≤ (allRBody n).length + 2 * (n - 1) := by omega
    _ = R n := allRBody_two_tails_eq_R hn
  omega

/-- A rank-one object of minimum distance at least `R n - 2` has a
carrier-chain log. A first undersized left parent saves at least three
letters in the replay. -/
theorem exists_carrierChain_of_joint_distance_ge_R_sub_two (hn : 3 ≤ n)
    (word : List Letter)
    (rank : packetRank (run (allRSelectedPair n) (singletonExecution n) word).placed = 1)
    (lower : ∀ representative, SameJointObject (allRSelectedPair n) representative word →
      R n - 2 ≤ representative.length) :
    ∃ a e : ZMod n, RealizesCarrierChain a e word := by
  let F := allRSelectedPair n
  obtain ⟨ms, schedule, chain, hlen, mergeBound, same, _, budget, _⟩ :=
    chronologicalLayout_with_finish hn F word
  rw [rank] at hlen budget
  have sizeBound (i : ℕ) (hi : i < ms.length) : ms[i].kU ≤ i + 1 := by
    have h := mergeBound i hi
    have hright := ms[i].hkV0
    omega
  have noRides : schedule.rides = [] :=
    List.length_eq_zero_iff.mp (by have h := budget.hcard; omega)
  have tail : schedule.word = pWord schedule.finalRot := by
    simp [FlowFinishSchedule.word, noRides]
  have hfinish := budget.hfin
  have hR : (allRBody n).length + 2 * (n - 1) = R n := allRBody_two_tails_eq_R hn
  have hlength := lower _ same
  rw [List.length_append, tail, pWord_length] at hlength
  have sizes (i : ℕ) (hi : i < ms.length) : ms[i].kU = i + 1 := by
    by_contra ne
    have short := lt_of_le_of_ne (sizeBound i hi) ne
    have deficit := layoutChain_length_add_three_le_of_left_size_deficit hn F
      chain hlen sizeBound ⟨i, hi, short⟩
    omega
  obtain ⟨a, body⟩ := layoutChainWord_eq_carrier_body_of_size_eq hn F chain hlen sizes
  let e : ZMod n := (schedule.finalRot : ZMod n)
  have he : e.val = schedule.finalRot := ZMod.val_natCast_of_lt (by omega)
  have canonical : layoutChainWord 0 ms ++ schedule.word = carrierChainWord a e := by
    rw [body, tail, carrierChainWord, allRAtWord, he, List.append_assoc]
  rw [canonical] at same
  have realizes := carrierChainWord_realizes hn a e
  exact ⟨a, e, ⟨same.1.symm.trans realizes.log_eq, same.2.symm.trans realizes.endpoint_eq⟩⟩

/-- A rank-one object outside the carrier-chain family has a representative
of length at most `R n - 3`. -/
theorem rank_one_non_carrierChain_representative_le_R_sub_three (hn : 3 ≤ n)
    (word : List Letter)
    (rank : packetRank (run (allRSelectedPair n) (singletonExecution n) word).placed = 1)
    (notChain : ¬ ∃ a e : ZMod n, RealizesCarrierChain a e word) :
    ∃ representative, SameJointObject (allRSelectedPair n) representative word ∧
      representative.length ≤ R n - 3 := by
  by_contra absent
  apply notChain
  apply exists_carrierChain_of_joint_distance_ge_R_sub_two hn word rank
  intro representative same
  by_contra! short
  exact absent ⟨representative, same, by omega⟩

/-- At distance at least `R n - 1` the rank constraint forces the object
into the rank-one carrier-chain subclass. -/
theorem exists_carrierChain_of_joint_distance_ge_R_sub_one (hn : 3 ≤ n)
    (word : List Letter)
    (lower : ∀ representative, SameJointObject (allRSelectedPair n) representative word →
      R n - 1 ≤ representative.length) :
    ∃ a e : ZMod n, RealizesCarrierChain a e word :=
  exists_carrierChain_of_joint_distance_ge_R_sub_two hn word
    (rank_one_of_joint_distance_ge_R_sub_one hn _ word lower)
    (fun w same => (show R n - 2 ≤ R n - 1 by omega).trans (lower w same))

private theorem joint_lengths_eq_carrier_chain_lengths {a e : ZMod n} {word : List Letter}
    (realizes : RealizesCarrierChain a e word) :
    {k | ∃ w, SameJointObject (allRSelectedPair n) w word ∧ w.length = k} =
      {k | ∃ w, RealizesCarrierChain a e w ∧ w.length = k} := by
  ext k
  constructor
  · rintro ⟨w, same, hlen⟩
    exact ⟨w, ⟨same.1.trans realizes.log_eq, same.2.trans realizes.endpoint_eq⟩, hlen⟩
  · rintro ⟨w, chain, hlen⟩
    exact ⟨w, ⟨chain.log_eq.trans realizes.log_eq.symm,
      chain.endpoint_eq.trans realizes.endpoint_eq.symm⟩, hlen⟩

/-- The entire second distance layer is given by the two carrier chains
with one unit of deficit in the first or the final rotation. -/
theorem joint_minimum_R_sub_one_iff (hn : 3 ≤ n) (word : List Letter) :
    IsLeast {k | ∃ w, SameJointObject (allRSelectedPair n) w word ∧ w.length = k}
      (R n - 1) ↔
      RealizesCarrierChain (1 : ZMod n) ((n - 2 : ℕ) : ZMod n) word ∨
      RealizesCarrierChain (2 : ZMod n) ((n - 1 : ℕ) : ZMod n) word := by
  constructor
  · intro minimum
    obtain ⟨a, e, realizes⟩ := exists_carrierChain_of_joint_distance_ge_R_sub_one hn word
      (fun w same => minimum.2 ⟨w, same, rfl⟩)
    rw [joint_lengths_eq_carrier_chain_lengths realizes] at minimum
    rcases (carrier_chain_minimum_R_sub_one_iff hn a e).mp minimum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl realizes
    · exact Or.inr realizes
  · rintro (left | right)
    · rw [joint_lengths_eq_carrier_chain_lengths left]
      exact (carrier_chain_minimum_R_sub_one_iff hn _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · rw [joint_lengths_eq_carrier_chain_lengths right]
      exact (carrier_chain_minimum_R_sub_one_iff hn _ _).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Exactly two pairs of complete ordered log and literal endpoint have
minimum realization length `R n - 1`. -/
theorem joint_R_sub_one_layer_ncard (hn : 3 ≤ n) :
    let F := allRSelectedPair n
    let seed := singletonExecution n
    let object := fun w : List Letter =>
      (completeFusionLog F seed w, (run F seed w).placed)
    (object '' {word | IsLeast {k | ∃ w, SameJointObject F w word ∧ w.length = k}
      (R n - 1)}).ncard = 2 := by
  intro F seed object
  let e₁ : ZMod n := (n - 2 : ℕ)
  let e₂ : ZMod n := (n - 1 : ℕ)
  let x₁ := (carrierChainLog (1 : ZMod n), endpointAt e₁)
  let x₂ := (carrierChainLog (2 : ZMod n), endpointAt e₂)
  have distinct : x₁ ≠ x₂ := fun eq => near_endpoints_ne hn (congrArg Prod.snd eq)
  have layer : object '' {word | IsLeast
      {k | ∃ w, SameJointObject F w word ∧ w.length = k} (R n - 1)} = {x₁, x₂} := by
    ext x
    constructor
    · rintro ⟨word, minimum, rfl⟩
      rcases (joint_minimum_R_sub_one_iff hn word).mp minimum with first | second
      · exact Set.mem_insert_iff.mpr (Or.inl (Prod.ext first.log_eq first.endpoint_eq))
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (Prod.ext second.log_eq second.endpoint_eq))
    · intro hx
      rcases Set.mem_insert_iff.mp hx with h | h
      · subst x
        have first := carrierChainWord_realizes hn (1 : ZMod n) e₁
        exact ⟨_, (joint_minimum_R_sub_one_iff hn _).mpr (Or.inl first),
          Prod.ext first.log_eq first.endpoint_eq⟩
      · rcases Set.mem_singleton_iff.mp h with rfl
        have second := carrierChainWord_realizes hn (2 : ZMod n) e₂
        exact ⟨_, (joint_minimum_R_sub_one_iff hn _).mpr (Or.inr second),
          Prod.ext second.log_eq second.endpoint_eq⟩
  rw [layer, Set.ncard_pair distinct]

/-- The joint objects at distance `R n - 2` are the three rank-one
carrier chains with total phase deficit two and the unique rank-two
maximizer. -/
theorem joint_minimum_R_sub_two_iff (hn : 3 ≤ n) (word : List Letter) :
    IsLeast {k | ∃ w, SameJointObject (allRSelectedPair n) w word ∧ w.length = k}
      (R n - 2) ↔
      RealizesCarrierChain (1 : ZMod n) ((n - 3 : ℕ) : ZMod n) word ∨
      RealizesCarrierChain (2 : ZMod n) ((n - 2 : ℕ) : ZMod n) word ∨
      RealizesCarrierChain (3 : ZMod n) ((n - 1 : ℕ) : ZMod n) word ∨
      SameJointObject (allRSelectedPair n) word (rankLayerWitness n 2) := by
  let F := allRSelectedPair n
  let seed := singletonExecution n
  let rank := packetRank (run F seed word).placed
  have budget : (if 2 = n then n - 1 else M n 2) = R n - 2 := by
    rw [if_neg (show 2 ≠ n by omega)]
    unfold M
    norm_num
    omega
  have rankTwo (hrank : rank = 2) :=
    joint_rank_layer_unique_attainer hn 2 (by omega) (by omega) word hrank
  have chainMinimum (a e : ZMod n) (realizes : RealizesCarrierChain a e word)
      (phases : (a = 1 ∧ e = ((n - 3 : ℕ) : ZMod n)) ∨
        (a = 2 ∧ e = ((n - 2 : ℕ) : ZMod n)) ∨
        (a = 3 ∧ e = ((n - 1 : ℕ) : ZMod n))) :
      IsLeast {k | ∃ w, SameJointObject F w word ∧ w.length = k} (R n - 2) := by
    rw [joint_lengths_eq_carrier_chain_lengths realizes]
    exact (carrier_chain_minimum_R_sub_two_iff hn a e).mpr phases
  constructor
  · intro minimum
    have lower (w : List Letter) (same : SameJointObject F w word) :
        R n - 2 ≤ w.length := minimum.2 ⟨w, same, rfl⟩
    have triangle : rank * (rank + 1) / 2 ≤ 3 :=
      rank_triangular_bound_of_joint_deficit hn F word 2 lower
    have rankPos : 1 ≤ rank := by
      have ordered := run_ordered F seed word (by omega) singletonExecution_ordered
      change 1 ≤ (packetSet (run F seed word).placed).card
      rw [packetSet_eq_placedBlocks _ ordered]
      exact sourceOrdered_blocks_card_pos _ ordered
    have rankLe : rank ≤ 2 := by
      by_contra! large
      have productGe : 12 ≤ rank * (rank + 1) :=
        Nat.mul_le_mul (by omega : 3 ≤ rank) (by omega : 4 ≤ rank + 1)
      omega
    by_cases one : rank = 1
    · obtain ⟨a, e, realizes⟩ :=
        exists_carrierChain_of_joint_distance_ge_R_sub_two hn word one lower
      rw [joint_lengths_eq_carrier_chain_lengths realizes] at minimum
      rcases (carrier_chain_minimum_R_sub_two_iff hn a e).mp minimum with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl realizes
      · exact Or.inr (Or.inl realizes)
      · exact Or.inr (Or.inr (Or.inl realizes))
    · refine Or.inr (Or.inr (Or.inr ((rankTwo (by omega)).mpr ?_)))
      rw [budget]
      exact lower
  · rintro (first | second | third | packed)
    · exact chainMinimum _ _ first (Or.inl ⟨rfl, rfl⟩)
    · exact chainMinimum _ _ second (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact chainMinimum _ _ third (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have two : rank = 2 := (congrArg packetRank packed.2).trans
        (rankLayerWitness_rank hn 2 (by omega) (by omega))
      have lower := (rankTwo two).mp packed
      rw [budget] at lower
      obtain ⟨v, log, endpoint, cost⟩ := joint_representative_le_rank_bound hn F word
      change v.length ≤ (if rank = n then n - 1 else M n rank) at cost
      rw [two, budget] at cost
      have same : SameJointObject F v word := ⟨log, endpoint⟩
      exact ⟨⟨v, same, le_antisymm cost (lower v same)⟩,
        fun _ ⟨w, hw, length⟩ => length ▸ lower w hw⟩

private theorem endpointAt_injective : Function.Injective (endpointAt (n := n)) := by
  intro e f eq
  by_contra ne
  have site := congrFun eq e
  simp [endpointAt, ne] at site

private theorem packetRank_endpointAt (e : ZMod n) : packetRank (endpointAt e) = 1 := by
  have packets : packetSet (endpointAt e) = {Finset.univ} := by
    ext packet
    rw [mem_packetSet, Finset.mem_singleton]
    constructor
    · rintro ⟨q, hq⟩
      by_cases eq : q = e
      · simpa [endpointAt, eq, eq_comm] using hq
      · simp [endpointAt, eq] at hq
    · rintro rfl
      exact ⟨e, by simp [endpointAt]⟩
  simp [packetRank, packets]

/-- Exactly four pairs of complete ordered log and literal endpoint have
minimum realization length `R n - 2`. -/
theorem joint_R_sub_two_layer_ncard (hn : 3 ≤ n) :
    let F := allRSelectedPair n
    let seed := singletonExecution n
    let object := fun w : List Letter =>
      (completeFusionLog F seed w, (run F seed w).placed)
    (object '' {word | IsLeast {k | ∃ w, SameJointObject F w word ∧ w.length = k}
      (R n - 2)}).ncard = 4 := by
  intro F seed object
  let e₁ : ZMod n := (n - 3 : ℕ)
  let e₂ : ZMod n := (n - 2 : ℕ)
  let e₃ : ZMod n := (n - 1 : ℕ)
  let x₁ := (carrierChainLog (1 : ZMod n), endpointAt e₁)
  let x₂ := (carrierChainLog (2 : ZMod n), endpointAt e₂)
  let x₃ := (carrierChainLog (3 : ZMod n), endpointAt e₃)
  let packed := rankLayerWitness n 2
  let x₄ := object packed
  have layer : object '' {word | IsLeast
      {k | ∃ w, SameJointObject F w word ∧ w.length = k} (R n - 2)} =
      {x₄, x₁, x₂, x₃} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨word, minimum, rfl⟩
      rcases (joint_minimum_R_sub_two_iff hn word).mp minimum with first | second | third | h
      · exact Or.inr (Or.inl (Prod.ext first.log_eq first.endpoint_eq))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext second.log_eq second.endpoint_eq)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext third.log_eq third.endpoint_eq)))
      · exact Or.inl (Prod.ext h.1 h.2)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨packed, (joint_minimum_R_sub_two_iff hn _).mpr
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), rfl⟩
      · have first := carrierChainWord_realizes hn (1 : ZMod n) e₁
        exact ⟨_, (joint_minimum_R_sub_two_iff hn _).mpr (Or.inl first),
          Prod.ext first.log_eq first.endpoint_eq⟩
      · have second := carrierChainWord_realizes hn (2 : ZMod n) e₂
        exact ⟨_, (joint_minimum_R_sub_two_iff hn _).mpr (Or.inr (Or.inl second)),
          Prod.ext second.log_eq second.endpoint_eq⟩
      · have third := carrierChainWord_realizes hn (3 : ZMod n) e₃
        exact ⟨_, (joint_minimum_R_sub_two_iff hn _).mpr (Or.inr (Or.inr (Or.inl third))),
          Prod.ext third.log_eq third.endpoint_eq⟩
  have distinct {a b e f : ZMod n} (hne : e.val ≠ f.val) :
      (carrierChainLog a, endpointAt e) ≠ (carrierChainLog b, endpointAt f) :=
    fun eq => hne (congrArg ZMod.val (endpointAt_injective (congrArg Prod.snd eq)))
  have he₁ : e₁.val = n - 3 := (val_eq_n_sub_iff 3 (by omega) e₁).mpr rfl
  have he₂ : e₂.val = n - 2 := (val_eq_n_sub_iff 2 (by omega) e₂).mpr rfl
  have he₃ : e₃.val = n - 1 := (val_eq_n_sub_iff 1 (by omega) e₃).mpr rfl
  have h₁₂ : x₁ ≠ x₂ := distinct (by omega)
  have h₁₃ : x₁ ≠ x₃ := distinct (by omega)
  have h₂₃ : x₂ ≠ x₃ := distinct (by omega)
  have rankDiff (a e : ZMod n) : x₄ ≠ (carrierChainLog a, endpointAt e) := by
    intro eq
    have rank := congrArg (fun x => packetRank x.2) eq
    change packetRank (run F seed packed).placed = packetRank (endpointAt e) at rank
    rw [rankLayerWitness_rank hn 2 (by omega) (by omega), packetRank_endpointAt] at rank
    omega
  have h₄ : x₄ ∉ ({x₁, x₂, x₃} : Set _) := by
    simp [x₁, x₂, x₃, rankDiff]
  have h₁ : x₁ ∉ ({x₂, x₃} : Set _) := by simp [h₁₂, h₁₃]
  rw [layer, Set.ncard_insert_of_notMem h₄, Set.ncard_insert_of_notMem h₁, Set.ncard_pair h₂₃]

end FusionLogEn
