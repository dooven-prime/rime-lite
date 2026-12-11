import FusionLogEn.JointDistanceLayers

/-! # Greedy cost deficit and carrier-chain rigidity -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay Finset
open RadiusArith

variable {n : ℕ} [NeZero n]

private theorem leg_lt_of_left_site_ne_zero (m : IntervalMerge n) (origin : ZMod n)
    (hleg : LegOk (m.target origin) m.kU) (hsite : m.a - origin ≠ 0) :
    rotToPort1 (m.target origin) + m.kU - 1 < n := by
  apply lt_of_le_of_ne hleg.2.2
  intro heq
  have hn := m.hkUn
  have hfull : rotToPort1 (m.target origin) + m.kU = n + 1 := by omega
  have hcast := congrArg (fun k : ℕ => (k : ZMod n)) hfull
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add, rotToPort1,
    ZMod.natCast_zmod_val, IntervalMerge.target] at hcast
  apply hsite
  linear_combination -hcast

/-- Consecutive merges lose a rotation when the new left parent is smaller
than the previous result parked at zero. -/
theorem layoutChain_leg_lt_of_previous_result_larger (hn : 2 ≤ n)
    (F : Finset (ZMod n)) {s : Execution n (ZMod n)} {origin : ZMod n}
    {ms : List (IntervalMerge n)} (chain : LayoutChain F s origin ms) :
    ∀ (i : ℕ) (hi : i + 1 < ms.length),
      (ms[i + 1]).kU < (ms[i]'(by omega)).kU + (ms[i]'(by omega)).kV →
      rotToPort1 (layoutChainVs origin ms (i + 1)) +
        layoutChainKs origin ms (i + 1) - 1 < n := by
  induction chain with
  | nil => simp
  | @cons s origin m rest hpark hocc hleft hright tail ih =>
      intro i hi hsize
      cases i with
      | zero =>
          cases rest with
          | nil => simp at hi
          | cons m' rest' =>
              cases tail with
              | cons hpark' hocc' hleft' hright' _ =>
                  have hzero := (interval_stage_from_strongParked hn F s origin m
                    hpark hleft hright).2.1
                  have hne : m'.a - m.a ≠ 0 := by
                    intro hsite
                    rw [hsite, hzero] at hleft'
                    have hcards := congrArg Finset.card (Option.some.inj hleft')
                    rw [IntervalMerge.U, cyclicInterval_card _ m.hsum,
                      cyclicInterval_card _ m'.hkUn.le] at hcards
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsize
                    omega
                  simpa [layoutChainVs, layoutChainKs] using
                    leg_lt_of_left_site_ne_zero m' m.a
                      (interval_stage_legOk hn _ _ _ hpark' hleft' hright' hocc') hne
      | succ i =>
          simpa only [layoutChainVs, layoutChainKs, Nat.succ_ne_zero, if_false,
            Nat.succ_sub_one] using ih i (by simpa using hi) (by simpa using hsize)

private theorem layoutChain_length_add_stage_deficit_le (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {s : Execution n (ZMod n)} {origin : ZMod n}
    {ms : List (IntervalMerge n)} (chain : LayoutChain F s origin ms)
    (hlen : ms.length = n - 1)
    (hsize : ∀ i (hi : i < ms.length), ms[i].kU ≤ i + 1)
    {i : ℕ} (hi : i < ms.length) (hi0 : 0 < i) (rotations pulls : ℕ)
    (hrotation : rotToPort1 (layoutChainVs origin ms i) + layoutChainKs origin ms i - 1 +
      rotations ≤ n)
    (hpull : layoutChainKs origin ms i + pulls ≤ i + 1) :
    (layoutChainWord origin ms).length + (rotations + pulls) ≤
      (allRBody n).length + (n - 1) := by
  let leg := fun k => rotToPort1 (layoutChainVs origin ms k) + layoutChainKs origin ms k - 1
  let size := layoutChainKs origin ms
  have h0 : leg 0 ≤ n - 1 := by
    have hfirst := hsize 0 (by omega)
    have hrot := rotToPort1_lt (layoutChainVs origin ms 0)
    dsimp only [leg]
    rw [layoutChainKs_get _ _ _ (by omega)]
    omega
  have hlegs : ∀ k, 1 ≤ k → k < n - 1 → leg k ≤ n := by
    intro k hk hkn
    exact (layoutChain_legOk (by omega) F chain k hk (by omega)).2.2
  have hsizes : ∀ k < n - 1, size k ≤ k + 1 := by
    intro k hk
    exact (layoutChainKs_get _ _ _ (by omega)).trans_le (hsize k (by omega))
  let leg' := fun k => if k = i then leg k + rotations else leg k
  let size' := fun k => if k = i then size k + pulls else size k
  have hsum : (∑ k ∈ range (n - 1), (leg' k + size' k)) =
      (∑ k ∈ range (n - 1), (leg k + size k)) + (rotations + pulls) := by
    have term : ∀ k, leg' k + size' k =
        leg k + size k + if k = i then rotations + pulls else 0 := by
      intro k
      by_cases h : k = i
      · simp [leg', size', h]; omega
      · simp [leg', size', h]
    simp [term, sum_add_distrib, mem_range.mpr (show i < n - 1 by omega)]
  have hbudget := greedy_phase_bound n (n - 1) (by omega) leg' size'
    (by simpa [leg', show 0 ≠ i by omega] using h0)
    (fun k hk hkn => by
      by_cases heq : k = i
      · simpa [leg', heq] using hrotation
      · simpa [leg', heq] using hlegs k hk hkn)
    (fun k hk => by
      by_cases heq : k = i
      · simpa [size', heq] using hpull
      · simpa [size', heq] using hsizes k hk)
  have hword : (layoutChainWord origin ms).length = ∑ k ∈ range (n - 1), (leg k + size k) := by
    rw [layoutChainWord_length_eq_sum, hlen]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    exact stageWordFrom_length_leg_k _
      (layoutChainKs_spec origin ms k (by simpa [hlen] using hk')).1
  rw [hsum, ← hword, show n - 1 - 1 = n - 2 by omega,
    show n - 1 + 1 = n by omega, greedy_phase_max_double n hn] at hbudget
  omega

/-- In a full-length layout, any left parent below its size budget forces a
loss of at least two letters from the fusion-phase budget. -/
theorem layoutChain_length_add_two_le_of_left_size_deficit (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {s : Execution n (ZMod n)} {origin : ZMod n}
    {ms : List (IntervalMerge n)} (chain : LayoutChain F s origin ms)
    (hlen : ms.length = n - 1)
    (hsize : ∀ i (hi : i < ms.length), ms[i].kU ≤ i + 1)
    (hshort : ∃ (i : ℕ) (hi : i < ms.length), ms[i].kU < i + 1) :
    (layoutChainWord origin ms).length + 2 ≤ (allRBody n).length + (n - 1) := by
  classical
  let Short := fun i => ∃ hi : i < ms.length, ms[i].kU < i + 1
  have existsShort : ∃ i, Short i := hshort
  let i := Nat.find existsShort
  obtain ⟨hi, hsi⟩ := Nat.find_spec existsShort
  change i < ms.length at hi
  change ms[i].kU < i + 1 at hsi
  have hi0 : 0 < i := by
    have positive := (ms[i]'hi).hkU0
    omega
  have hip : i - 1 < ms.length := by omega
  have hp : (ms[i - 1]).kU = i := by
    have hbefore : ¬ Short (i - 1) := Nat.find_min existsShort (by omega)
    have hupper := hsize (i - 1) hip
    by_contra hne
    exact hbefore ⟨hip, by omega⟩
  have hidx : i - 1 + 1 = i := by omega
  have hleg := layoutChain_leg_lt_of_previous_result_larger (by omega) F chain (i - 1)
    (by omega) (by
      have hv := (ms[i - 1]'hip).hkV0
      simp only [hidx]
      omega)
  rw [hidx] at hleg
  exact layoutChain_length_add_stage_deficit_le hn F chain hlen hsize hi hi0 1 1 hleg (by
    rw [layoutChainKs_get _ _ _ hi]
    omega)

private theorem allRCarrier_card {j : ℕ} (hj : j < n) :
    (allRCarrier n j).card = j + 1 := by
  have interval : allRCarrier n j = cyclicInterval 0 (j + 1) := by
    ext a
    simp only [allRCarrier, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cyclicInterval, zero_add]
    constructor
    · intro h
      exact ⟨a.val, by omega, (ZMod.natCast_zmod_val a).symm⟩
    · rintro ⟨k, hk, rfl⟩
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
  rw [interval, cyclicInterval_card _ (by omega)]

private theorem boundary_left_parent {s : Execution n (ZMod n)} {origin : ZMod n}
    {m : IntervalMerge n} {j : ℕ} (hj : j < n)
    (boundary : s.placed = mapPlaced (shiftBy origin) (allRBoundaryPlaced j))
    (hleft : s.placed (m.a - origin) = some m.U) :
    (m.a = origin ∧ m.kU = j + 1) ∨ (j < (m.a - origin).val ∧ m.kU = 1) := by
  let q := m.a - origin
  change s.placed q = some m.U at hleft
  rw [boundary] at hleft
  have leftCard : m.U.card = m.kU := cyclicInterval_card _ m.hkUn.le
  by_cases hq : q = 0
  · simp only [mapPlaced, allRBoundaryPlaced, if_pos hq, Option.map_some] at hleft
    have cardEq := congrArg Finset.card (Option.some.inj hleft)
    rw [Finset.card_map, allRCarrier_card hj, leftCard] at cardEq
    exact Or.inl ⟨sub_eq_zero.mp hq, cardEq.symm⟩
  · simp only [mapPlaced, allRBoundaryPlaced, if_neg hq] at hleft
    split at hleft
    · simp at hleft
    · rename_i hgap
      simp only [Option.map_some] at hleft
      have cardEq := congrArg Finset.card (Option.some.inj hleft)
      rw [Finset.card_map, Finset.card_singleton, leftCard] at cardEq
      exact Or.inr ⟨Nat.lt_of_not_ge hgap, cardEq.symm⟩

private theorem saturated_boundary_stage (hn : 3 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} {origin : ZMod n} {m : IntervalMerge n}
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 2)
    (boundary : s.placed = mapPlaced (shiftBy origin) (allRBoundaryPlaced j))
    (hleft : s.placed (m.a - origin) = some m.U) (hsize : m.kU = j + 1) :
    stageWordFrom (m.target origin) m.kU = allRStage n j ∧
      (run F s (stageWordFrom (m.target origin) m.kU)).placed =
        mapPlaced (shiftBy m.a) (allRBoundaryPlaced (j + 1)) := by
  have ha := ((boundary_left_parent (by omega) boundary hleft).resolve_right (by
    rintro ⟨_, singleton⟩
    omega)).1
  have target : m.target origin = ((j + 1 : ℕ) : ZMod n) := by
    simp [IntervalMerge.target, ha, hsize]
  have rot : rotToPort1 (((j + 1 : ℕ) : ZMod n)) = n - j := by
    have := carrier_continuation_leg_eq_n (n := n) (k := j + 1) (by omega) (by omega)
    omega
  have stage : stageWordFrom (m.target origin) m.kU = allRStage n j := by
    rw [target, hsize, stageWordFrom, stageWord, rot]
    simp only [rideWord, allRStage, List.append_assoc]
  let base : Execution n (ZMod n) := ⟨allRBoundaryPlaced j, none, []⟩
  have placed := (allRStage_execution hn hj hjn F base rfl).1
  refine ⟨stage, ?_⟩
  rw [stage, run_placed_map (shiftBy origin) F F base s boundary, placed, ha]

private theorem singleton_first_stage (hn : 3 ≤ n) (F : Finset (ZMod n))
    (m : IntervalMerge n) (hsize : m.kU = 1) :
    stageWordFrom (m.target 0) m.kU = pWord (-m.a).val ++ [.d] ∧
      (run F (singletonExecution n) (stageWordFrom (m.target 0) m.kU)).placed =
        mapPlaced (shiftBy m.a) (allRBoundaryPlaced 1) := by
  have word : stageWordFrom (m.target 0) m.kU = pWord (-m.a).val ++ [.d] := by
    simp [stageWordFrom, IntervalMerge.target, hsize, first_stage_rot_eq,
      stageWord, rideWord, pdWord]
  let rotated := run F (singletonExecution n) (pWord (-m.a).val)
  have hrot : rotated.placed = mapPlaced (shiftBy m.a) (singletonExecution n).placed := by
    simpa only [rotated, pWord_eq_replicate] using
      rotated_seed_eq_map_shift F (-m.a).val m.a (ZMod.natCast_zmod_val _)
  refine ⟨word, ?_⟩
  rw [word, run_append,
    run_placed_map (shiftBy m.a) (allRSelectedPair n) F (singletonExecution n) rotated hrot]
  exact congrArg (mapPlaced (shiftBy m.a)) (allRRegistered_boundary hn)

private theorem layoutChainWord_eq_stages_from_boundary (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {s : Execution n (ZMod n)} {origin : ZMod n}
    {ms : List (IntervalMerge n)} (chain : LayoutChain F s origin ms)
    (j : ℕ) (hj : 1 ≤ j) (hlen : j + ms.length < n)
    (boundary : s.placed = mapPlaced (shiftBy origin) (allRBoundaryPlaced j))
    (sizes : ∀ i (hi : i < ms.length), ms[i].kU = j + i + 1) :
    layoutChainWord origin ms = (List.range ms.length).flatMap
      (fun i => allRStage n (j + i)) := by
  induction chain generalizing j with
  | nil => rfl
  | @cons s origin m rest _ _ hleft _ _ ih =>
      have hsize : m.kU = j + 1 := sizes 0 (by simp)
      obtain ⟨hstage, hnext⟩ := saturated_boundary_stage hn F hj
        (by simp only [List.length_cons] at hlen; omega) boundary hleft hsize
      have htail := ih (j + 1) (by omega)
        (by simp only [List.length_cons] at hlen; omega) hnext (fun i hi => by
          have h := sizes (i + 1) (by simpa using hi)
          simp only [List.getElem_cons_succ] at h
          omega)
      rw [layoutChainWord, hstage, htail, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map, add_zero]
      congr 1
      apply List.flatMap_congr
      intro i _
      change allRStage n (j + 1 + i) = allRStage n (j + (i + 1))
      rw [Nat.add_right_comm j 1 i, Nat.add_assoc]

/-- Saturation of the left-parent sizes forces the carrier-chain fusion word.
After the first stage the parked carrier is the only nonsingleton packet. -/
theorem layoutChainWord_eq_carrier_body_of_size_eq (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length = n - 1)
    (sizes : ∀ i (hi : i < ms.length), ms[i].kU = i + 1) :
    ∃ a : ZMod n, layoutChainWord 0 ms = pWord (-a).val ++ allRBody n := by
  cases ms with
  | nil => simp at hlen; omega
  | cons m rest =>
      cases chain with
      | cons _ _ _ _ tail =>
          have hsize : m.kU = 1 := sizes 0 (by simp)
          obtain ⟨hfirst, boundary⟩ := singleton_first_stage hn F m hsize
          have restLength : rest.length = n - 2 := by
            simp only [List.length_cons] at hlen
            omega
          have htail := layoutChainWord_eq_stages_from_boundary hn F tail 1 (by omega)
            (by omega) boundary (fun i hi => by
              have h := sizes (i + 1) (Nat.add_lt_add_right hi 1)
              rw [Nat.add_comm 1 i]
              exact h)
          refine ⟨m.a, ?_⟩
          simp [layoutChainWord, hfirst, htail, restLength, allRBody, allRStages,
            List.append_assoc, Nat.add_comm]

/-- After a parked carrier boundary, the first undersized stage is forced to
use a singleton strictly beyond the parked carrier and pays the corresponding
rotation loss. This interface is also used for segments beginning at a later
saturated stage. -/
theorem layoutChain_first_size_deficit_from_boundary (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {s : Execution n (ZMod n)} {origin : ZMod n}
    {ms : List (IntervalMerge n)} (chain : LayoutChain F s origin ms)
    (j : ℕ) (hj : 1 ≤ j) (hlen : j + ms.length < n)
    (boundary : s.placed = mapPlaced (shiftBy origin) (allRBoundaryPlaced j))
    (i : ℕ) (hi : i < ms.length)
    (earlier : ∀ k (hk : k < ms.length), k < i → ms[k].kU = j + k + 1)
    (short : ms[i].kU < j + i + 1) :
    ∃ q : ZMod n, j + i < q.val ∧ layoutChainKs origin ms i = 1 ∧
      rotToPort1 (layoutChainVs origin ms i) = n - q.val := by
  induction chain generalizing j i with
  | nil => simp at hi
  | @cons s origin m rest _ _ hleft _ _ ih =>
      cases i with
      | zero =>
          have short' : m.kU < j + 1 := short
          obtain ⟨hsite, hsize⟩ := (boundary_left_parent (by omega) boundary hleft).resolve_left
            (fun h => (Nat.ne_of_lt short') h.2)
          let q := m.a - origin
          have hq : q ≠ 0 := by
            intro eq
            have h := hsite
            change j < q.val at h
            rw [eq, ZMod.val_zero] at h
            omega
          have ht : m.target origin = q + 1 := by simp [IntervalMerge.target, q, hsize]
          refine ⟨q, hsite, hsize, ?_⟩
          rw [show layoutChainVs origin (m :: rest) 0 = m.target origin from rfl,
            ht, first_stage_rot_eq, ZMod.neg_val, if_neg hq]
      | succ i =>
          have hsize : m.kU = j + 1 := earlier 0 (by simp) (by omega)
          obtain ⟨_, hnext⟩ := saturated_boundary_stage hn F hj
            (by simp only [List.length_cons] at hlen; omega) boundary hleft hsize
          have hi' : i < rest.length := by simpa using hi
          obtain ⟨q, hsite, hsize', hrot⟩ := ih (j + 1) (by omega)
            (by simp only [List.length_cons] at hlen; omega) hnext i hi' (fun k hk hk' => by
              have h := earlier (k + 1) (Nat.add_lt_add_right hk 1) (by omega)
              simp only [List.getElem_cons_succ] at h
              omega) (by simp only [List.getElem_cons_succ] at short; omega)
          refine ⟨q, by omega, ?_, ?_⟩
          · simpa only [layoutChainKs, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using hsize'
          · simpa only [layoutChainVs, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using hrot

/-- At the first undersized stage `i` of a singleton-seed layout, the left
parent is a singleton at an occupied site with residue above `i`. The stage
loses `i` pulls and at least `i + 1` rotations from its budget. -/
theorem layoutChain_first_size_deficit_cost_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms) (hlen : ms.length < n)
    (i : ℕ) (hi : i < ms.length)
    (earlier : ∀ k (hk : k < ms.length), k < i → ms[k].kU = k + 1)
    (short : ms[i].kU < i + 1) :
    0 < i ∧ layoutChainKs 0 ms i = 1 ∧
      rotToPort1 (layoutChainVs 0 ms i) + (i + 1) ≤ n := by
  have hi0 : 0 < i := by have := ms[i].hkU0; omega
  cases ms with
  | nil => simp at hi
  | cons m rest =>
      cases chain with
      | cons _ _ _ _ tail =>
          have hsize : m.kU = 1 := earlier 0 (by simp) hi0
          obtain ⟨_, boundary⟩ := singleton_first_stage hn F m hsize
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          have hk : k < rest.length := by simpa using hi
          obtain ⟨q, hsite, hsize', hrot⟩ := layoutChain_first_size_deficit_from_boundary
            hn F tail 1 (by omega) (by simpa [Nat.add_comm] using hlen) boundary k hk
            (fun l hl hl' => by
              have h := earlier (l + 1) (Nat.add_lt_add_right hl 1) (by omega)
              simp only [List.getElem_cons_succ] at h
              omega) (by simp only [List.getElem_cons_succ] at short; omega)
          refine ⟨hi0, ?_, ?_⟩
          · simpa only [layoutChainKs, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using hsize'
          · simp only [layoutChainVs, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
            rw [hrot]
            have := ZMod.val_lt q
            omega

/-- A full-length layout with its first undersized left parent at index `i`
loses at least `2*i+1` letters from the fusion-phase budget. -/
theorem layoutChain_length_add_first_size_deficit_le (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms) (hlen : ms.length = n - 1)
    (hsize : ∀ k (hk : k < ms.length), ms[k].kU ≤ k + 1)
    (i : ℕ) (hi : i < ms.length)
    (earlier : ∀ k (hk : k < ms.length), k < i → ms[k].kU = k + 1)
    (short : ms[i].kU < i + 1) :
    (layoutChainWord 0 ms).length + (2 * i + 1) ≤ (allRBody n).length + (n - 1) := by
  obtain ⟨hi0, size, rotations⟩ := layoutChain_first_size_deficit_cost_bound hn F chain
    (by omega) i hi earlier short
  have deficit := layoutChain_length_add_stage_deficit_le hn F chain hlen hsize hi hi0
    (i + 1) i (by rw [size]; omega) (by rw [size]; omega)
  omega

/-- Any departure from saturated left-parent sizes costs at least three
letters in the rank-one replay budget. -/
theorem layoutChain_length_add_three_le_of_left_size_deficit (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms) (hlen : ms.length = n - 1)
    (hsize : ∀ k (hk : k < ms.length), ms[k].kU ≤ k + 1)
    (hshort : ∃ (i : ℕ) (hi : i < ms.length), ms[i].kU < i + 1) :
    (layoutChainWord 0 ms).length + 3 ≤ (allRBody n).length + (n - 1) := by
  classical
  let undersized := fun i => ∃ hi : i < ms.length, ms[i].kU < i + 1
  have existsUndersized : ∃ i, undersized i := hshort
  let i := Nat.find existsUndersized
  obtain ⟨hi, short⟩ := Nat.find_spec existsUndersized
  change i < ms.length at hi
  change ms[i].kU < i + 1 at short
  have hi0 : 0 < i := by have := ms[i].hkU0; omega
  have earlier (k : ℕ) (hk : k < ms.length) (hki : k < i) : ms[k].kU = k + 1 := by
    have bound := hsize k hk
    by_contra ne
    exact Nat.find_min existsUndersized hki ⟨hk, lt_of_le_of_ne bound ne⟩
  have deficit := layoutChain_length_add_first_size_deficit_le hn F chain hlen hsize
    i hi earlier short
  omega

end FusionLogEn
