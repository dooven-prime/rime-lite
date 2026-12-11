import FusionLogEn.RankLayerUnique
import FusionLogEn.RankOneCarrierDeficit

/-! # Localization of defects in near-extremal chronological layouts -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay Finset
open RadiusArith

variable {n : ℕ} [NeZero n]

private theorem other_packet_card_eq_one
    (P : Placement n (Finset (ZMod n))) (ordered : SourceOrdered P)
    {A B : Finset (ZMod n)} (hA : A ∈ packetSet P) (hB : B ∈ packetSet P)
    (distinct : B ≠ A) (saturated : A.card + packetRank P = n + 1) :
    B.card = 1 := by
  classical
  have disjoint : (↑(packetSet P) : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    rw [packetSet_eq_placedBlocks P ordered]
    exact fun C hC D hD ne => sourceOrdered_blocks_disjoint P ordered C D hC hD ne
  have total : (∑ C ∈ packetSet P, C.card) ≤ n := by
    have hcard := Finset.card_biUnion disjoint
    simp only [id_eq] at hcard
    rw [← hcard]
    simpa using Finset.card_le_univ ((packetSet P).biUnion id)
  have nonempty (C : Finset (ZMod n)) (hc : C ∈ packetSet P) : 1 ≤ C.card := by
    obtain ⟨q, hq⟩ := (mem_packetSet P C).mp hc
    exact Finset.card_pos.mpr (sourceOrdered_packet_nonempty P ordered q C hq)
  have member : B ∈ (packetSet P).erase A := mem_erase.mpr ⟨distinct, hB⟩
  let others := ((packetSet P).erase A).erase B
  have hothers : others.card ≤ ∑ C ∈ others, C.card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (sum_le_sum (s := others) (fun C hC => nonempty C (mem_of_mem_erase (mem_of_mem_erase hC))))
  have hcount : others.card = packetRank P - 1 - 1 := by
    simp only [others, card_erase_of_mem member, card_erase_of_mem hA, packetRank]
  have two : 2 ≤ packetRank P := by
    have sub : ({B, A} : Finset (Finset (ZMod n))) ⊆ packetSet P := by
      intro C hC
      simp only [mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact hB
      · exact hA
    have le := card_le_card sub
    rw [card_pair distinct] at le
    exact le
  rw [← sum_erase_add (packetSet P) (fun C => C.card) hA,
    ← sum_erase_add ((packetSet P).erase A) (fun C => C.card) member] at total
  change (∑ C ∈ others, C.card) + B.card + A.card ≤ n at total
  have := nonempty B hB
  omega

private theorem map_allRCarrier_eq_interval (a : ZMod n) {t : ℕ} (ht : t < n) :
    (allRCarrier n t).map (shiftBy a) = cyclicInterval a (t + 1) := by
  ext x
  simp only [mem_map, allRCarrier, mem_filter, mem_univ, true_and, mem_cyclicInterval]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.val, by omega, ?_⟩
    simp [shiftBy, add_comm]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i : ZMod n), ?_, ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · simp [shiftBy, add_comm]

private theorem StrongParked.eq_boundary_of_saturated_packet
    {P : Placement n (Finset (ZMod n))} {a : ZMod n} {t : ℕ}
    (parked : StrongParked P a) (ordered : SourceOrdered P) (ht : t < n)
    (atZero : P 0 = some (cyclicInterval a (t + 1))) (rank : packetRank P + t = n) :
    P = mapPlaced (shiftBy a) (allRBoundaryPlaced t) := by
  let A := cyclicInterval a (t + 1)
  have hA : A ∈ packetSet P := (mem_packetSet _ _).mpr ⟨0, atZero⟩
  have hsat : A.card + packetRank P = n + 1 := by
    rw [show A.card = t + 1 from cyclicInterval_card a (by omega)]
    omega
  funext q
  by_cases hq : q = 0
  · subst q
    simp only [mapPlaced, allRBoundaryPlaced, if_true, Option.map_some]
    rw [map_allRCarrier_eq_interval a ht]
    exact atZero
  by_cases hgap : q.val ≤ t
  · have hv : 0 < q.val := by
      have hq0 : q.val ≠ 0 := by
        intro hz
        apply hq
        apply ZMod.val_injective
        simpa using hz
      omega
    have empty := parked.2 0 A (t + 1) atZero (by omega) (by omega)
      (by simp [A]) q.val (by omega) (by omega)
    simpa only [mapPlaced, allRBoundaryPlaced, if_neg hq, if_pos hgap, Option.map_none,
      zero_add, ZMod.natCast_zmod_val] using empty
  · have outside : a + q ∉ A := by
      intro ha
      obtain ⟨i, hi, eq⟩ := mem_cyclicInterval.mp ha
      have hval := congrArg ZMod.val (add_left_cancel eq)
      rw [ZMod.val_natCast_of_lt (by omega)] at hval
      omega
    obtain ⟨B, hB, hab⟩ := sourceOrdered_blocks_cover P ordered (a + q)
    rw [← packetSet_eq_placedBlocks P ordered] at hB
    obtain ⟨p, hp⟩ := (mem_packetSet P B).mp hB
    have card := other_packet_card_eq_one P ordered hA hB
      (fun eq => outside (eq ▸ hab)) hsat
    obtain ⟨k, _, hkn, name⟩ := parked.1 p B hp
    have hk : k = 1 := by
      simpa only [name, cyclicInterval_card _ hkn] using card
    have name' : B = {a + p} := by simpa [hk, cyclicInterval_one] using name
    have site : q = p := by
      rw [name', mem_singleton] at hab
      exact add_left_cancel hab
    subst p
    simpa [mapPlaced, allRBoundaryPlaced, hq, hgap, shiftBy, name', add_comm] using hp

private theorem LayoutChain.split_at_append (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} {origin : ZMod n}
    (pre rest : List (IntervalMerge n)) (chain : LayoutChain F s origin (pre ++ rest)) :
    LayoutChain F s origin pre ∧
      LayoutChain F (run F s (layoutChainWord origin pre))
        (mergesFinalOrigin origin pre) rest := by
  induction pre generalizing s origin with
  | nil =>
      simp only [List.nil_append] at chain
      cases chain with
      | nil parked occupied =>
          exact ⟨.nil parked occupied,
            by simpa [layoutChainWord, run, mergesFinalOrigin] using
              (LayoutChain.nil parked occupied)⟩
      | cons parked occupied left right tail =>
          exact ⟨.nil parked occupied,
            by simpa [layoutChainWord, run, mergesFinalOrigin] using
              (LayoutChain.cons parked occupied left right tail)⟩
  | cons m pre ih =>
      cases chain with
      | cons parked occupied left right tail =>
          obtain ⟨first, second⟩ := ih tail
          exact ⟨.cons parked occupied left right first,
            by simpa only [layoutChainWord, run_append, mergesFinalOrigin] using second⟩

private theorem layoutChainVs_after_prefix (origin : ZMod n) (pre rest : List (IntervalMerge n))
    (i : ℕ) :
    layoutChainVs origin (pre ++ rest) (pre.length + i) =
      layoutChainVs (mergesFinalOrigin origin pre) rest i := by
  induction pre generalizing origin with
  | nil => simp [mergesFinalOrigin]
  | cons m pre ih =>
      simp only [List.cons_append, List.length_cons, layoutChainVs, mergesFinalOrigin,
        show pre.length + 1 + i ≠ 0 by omega, if_false,
        show pre.length + 1 + i - 1 = pre.length + i by omega]
      exact ih m.a

private theorem layoutChainKs_after_prefix (origin : ZMod n) (pre rest : List (IntervalMerge n))
    (i : ℕ) :
    layoutChainKs origin (pre ++ rest) (pre.length + i) =
      layoutChainKs (mergesFinalOrigin origin pre) rest i := by
  induction pre generalizing origin with
  | nil => simp [mergesFinalOrigin]
  | cons m pre ih =>
      simp only [List.cons_append, List.length_cons, layoutChainKs, mergesFinalOrigin,
        show pre.length + 1 + i ≠ 0 by omega, if_false,
        show pre.length + 1 + i - 1 = pre.length + i by omega]
      exact ih m.a

private theorem LayoutChain.take (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)}
    (chain : LayoutChain F s origin ms) (i : ℕ) :
    LayoutChain F s origin (ms.take i) :=
  (LayoutChain.split_at_append F (ms.take i) (ms.drop i)
    ((List.take_append_drop i ms).symm ▸ chain)).1

private theorem LayoutChain.drop (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)}
    (chain : LayoutChain F s origin ms) (i : ℕ) :
    LayoutChain F (run F s (layoutChainWord origin (ms.take i)))
      (mergesFinalOrigin origin (ms.take i)) (ms.drop i) :=
  (LayoutChain.split_at_append F (ms.take i) (ms.drop i)
    ((List.take_append_drop i ms).symm ▸ chain)).2

private theorem seed_layout_prefix_rank (hn : 3 ≤ n) (F : Finset (ZMod n))
    {pre : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 pre) :
    packetRank (run F (singletonExecution n) (layoutChainWord 0 pre)).placed +
      pre.length = n := by
  have ledger := packetRank_run_ledger F (singletonExecution n)
    (layoutChainWord 0 pre) hn singletonExecution_ordered
  rwa [← completeFusionLog_eq_eventTrace, layoutChain_completeFusionLog (by omega) F chain,
    List.length_map, singleton_packetRank] at ledger

/-- Both ordered parents are present in the actual state after the layout prefix. -/
theorem LayoutChain.parents_at (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)}
    (chain : LayoutChain F s origin ms) (i : ℕ) (hi : i < ms.length) :
    let source := (run F s (layoutChainWord origin (ms.take i))).placed
    let m := ms[i]
    let q := m.a - mergesFinalOrigin origin (ms.take i)
    source q = some m.U ∧ source (q + (m.kU : ZMod n)) = some m.V := by
  have suffix := chain.drop F i
  rw [List.drop_eq_getElem_cons hi] at suffix
  cases suffix with
  | cons _ _ left right _ => exact ⟨left, right⟩

/-- In a common prefix state after at least one merge, the saturated left
parent is the unique packet of size greater than one. -/
theorem layoutChain_saturated_offset_eq_of_take_eq (hn : 3 ≤ n) (F : Finset (ZMod n))
    {ms ts : List (IntervalMerge n)}
    (cm : LayoutChain F (singletonExecution n) 0 ms)
    (ct : LayoutChain F (singletonExecution n) 0 ts)
    {i : ℕ} (hi : 0 < i) (hm : i < ms.length) (ht : i < ts.length)
    (prefixEq : ms.take i = ts.take i) (satM : ms[i].kU = i + 1)
    (satT : ts[i].kU = i + 1) :
    ms[i].a - mergesFinalOrigin 0 (ms.take i) =
      ts[i].a - mergesFinalOrigin 0 (ts.take i) := by
  let P := (run F (singletonExecution n) (layoutChainWord 0 (ms.take i))).placed
  have ordered : SourceOrdered P := run_ordered F (singletonExecution n) _ (by omega)
    singletonExecution_ordered
  have leftM := (cm.parents_at F i hm).1
  have leftT := (ct.parents_at F i ht).1
  rw [← prefixEq] at leftT
  have memM : ms[i].U ∈ packetSet P := (mem_packetSet _ _).mpr ⟨_, leftM⟩
  have memT : ts[i].U ∈ packetSet P := (mem_packetSet _ _).mpr ⟨_, leftT⟩
  have cardM : ms[i].U.card = i + 1 := by
    rw [IntervalMerge.U, cyclicInterval_card _ ms[i].hkUn.le, satM]
  have cardT : ts[i].U.card = i + 1 := by
    rw [IntervalMerge.U, cyclicInterval_card _ ts[i].hkUn.le, satT]
  have rank : packetRank P + i = n := by
    have ledger := seed_layout_prefix_rank hn F (cm.take F i)
    simpa [P, List.length_take, Nat.min_eq_left hm.le] using ledger
  have same : ts[i].U = ms[i].U := by
    by_contra ne
    have one := other_packet_card_eq_one P ordered memM memT ne (by omega)
    omega
  rw [← prefixEq]
  exact sourceOrdered_uniquePackets P ordered _ _ _ leftM (by simpa only [same] using leftT)

/-- A single saturated stage reestablishes the one-carrier boundary, even
when earlier mergers were undersized. The index is zero based. -/
theorem saturated_stage_resets_boundary (hn : 3 ≤ n) (F : Finset (ZMod n))
    {ms : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 ms)
    (i : ℕ) (hi : i < ms.length) (saturated : ms[i].kU = i + 1)
    (mergeBound : ms[i].kU + ms[i].kV ≤ i + 2) :
    (run F (singletonExecution n) (layoutChainWord 0 (ms.take (i + 1)))).placed =
      mapPlaced (shiftBy ms[i].a) (allRBoundaryPlaced (i + 1)) := by
  let pre := ms.take i
  let m := ms[i]
  let source := run F (singletonExecution n) (layoutChainWord 0 pre)
  let origin := mergesFinalOrigin (0 : ZMod n) pre
  let stepWord := stageWordFrom (m.target origin) m.kU
  have hprefix : ms.take (i + 1) = pre ++ [m] := by
    rw [List.take_concat_get' ms i hi]
  have hchain := chain.take F (i + 1)
  rw [hprefix] at hchain
  have single := (hchain.split_at_append F pre [m]).2
  change LayoutChain F source origin [m] at single
  cases single with
  | cons parked _ atLeft atRight _ =>
      obtain ⟨nextParked, atZero, _⟩ :=
        interval_stage_from_strongParked (by omega) F source origin m parked atLeft atRight
      change m.kU = i + 1 at saturated
      have hsize : m.kU + m.kV = i + 2 := by
        have hmerge : m.kU + m.kV ≤ i + 2 := by simpa [m] using mergeBound
        rw [saturated] at hmerge
        have hkv : m.kV = 1 := by
          have := m.hkV0
          omega
        rw [saturated, hkv]
      have ht : i + 1 < n := by have := m.hsum; omega
      rw [hprefix, run_layoutChainWord_append F, layoutChainWord, layoutChainWord, List.append_nil]
      change (run F source stepWord).placed = _
      have ordered := run_ordered F source stepWord (by omega)
        (run_ordered F (singletonExecution n) (layoutChainWord 0 pre) (by omega)
          singletonExecution_ordered)
      refine nextParked.eq_boundary_of_saturated_packet ordered ht ?_ ?_
      · rw [hsize] at atZero
        exact atZero
      · have ledger := seed_layout_prefix_rank hn F hchain
        rw [run_layoutChainWord_append F, layoutChainWord, layoutChainWord, List.append_nil,
          List.length_append, List.length_singleton] at ledger
        have hlen : pre.length = i := by simp [pre, Nat.min_eq_left hi.le]
        rwa [hlen] at ledger

/-- The first undersized stage after a parked carrier boundary has both a
singleton left parent and a combined local budget deficit of at least
`2*j+1`. Here `j` is the number of fusions already completed at that
boundary. -/
theorem first_undersized_stage_after_boundary_budget (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {s : Execution n (ZMod n)} {origin : ZMod n}
    {ms : List (IntervalMerge n)} (chain : LayoutChain F s origin ms)
    (j : ℕ) (hj : 1 ≤ j) (hlen : j + ms.length < n)
    (boundary : s.placed = mapPlaced (shiftBy origin) (allRBoundaryPlaced j))
    (short : ∃ m rest, ms = m :: rest ∧ m.kU < j + 1) :
    layoutChainKs origin ms 0 = 1 ∧
      rotToPort1 (layoutChainVs origin ms 0) + layoutChainKs origin ms 0 +
          (2 * j + 1) ≤
        n + (j + 1) := by
  obtain ⟨m, rest, hms, short'⟩ := short
  subst ms
  obtain ⟨q, hq, hsize, hrot⟩ :=
    layoutChain_first_size_deficit_from_boundary hn F chain j hj
      (by simpa using hlen) boundary 0 (by simp)
      (by intro k hk hki; omega) short'
  constructor
  · simpa only [layoutChainKs] using hsize
  · rw [hrot, hsize]
    have qlt : q.val < n := ZMod.val_lt q
    omega

/-- Transport the boundary-local deficit estimate back to the original
chronological stage index. The preceding saturated stage supplies the
canonical parked boundary for the suffix. -/
theorem undersized_stage_after_saturation_budget (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length < n)
    (mergeBound : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    (j : ℕ) (hj : 1 ≤ j) (hcurrent : j < ms.length)
    (saturated : ms[j - 1].kU = j)
    (short : ms[j].kU < j + 1) :
    layoutChainKs 0 ms j = 1 ∧
      rotToPort1 (layoutChainVs 0 ms j) + layoutChainKs 0 ms j + (2 * j + 1) ≤
        n + (j + 1) := by
  let previous := ms[j - 1]
  let prePart := ms.take j
  let suffix := ms.drop j
  have hprev : j - 1 < ms.length := by omega
  have hprefix : prePart = ms.take (j - 1) ++ [previous] := by
    dsimp [prePart, previous]
    have hindex : j - 1 + 1 = j := by omega
    calc
      ms.take j = ms.take (j - 1 + 1) := by rw [hindex]
      _ = ms.take (j - 1) ++ [ms[j - 1]] :=
        (List.take_concat_get' ms (j - 1) hprev).symm
  have hprefixLength : prePart.length = j := by
    simp only [prePart, List.length_take, Nat.min_eq_left (by omega : j ≤ ms.length)]
  have horigin : mergesFinalOrigin 0 prePart = previous.a := by
    rw [hprefix, mergesFinalOrigin_append, mergesFinalOrigin_singleton]
  have hsat : ms[j - 1].kU = (j - 1) + 1 := by omega
  have hboundary := saturated_stage_resets_boundary hn F chain (j - 1) hprev
    hsat
    (by simpa [previous] using mergeBound (j - 1) hprev)
  rw [show j - 1 + 1 = j by omega] at hboundary
  have hboundary' :
      (run F (singletonExecution n) (layoutChainWord 0 prePart)).placed =
        mapPlaced (shiftBy (mergesFinalOrigin 0 prePart)) (allRBoundaryPlaced j) := by
    simpa [prePart, previous, horigin] using hboundary
  have hsuffix := chain.drop F j
  have hsuffixBound : j + suffix.length < n := by
    simp only [suffix, List.length_drop]
    omega
  have hshortSuffix : ∃ m rest, suffix = m :: rest ∧ m.kU < j + 1 := by
    refine ⟨ms[j], ms.drop (j + 1), ?_, ?_⟩
    · exact List.drop_eq_getElem_cons hcurrent
    · simpa using short
  have hsuffix' : LayoutChain F
      (run F (singletonExecution n) (layoutChainWord 0 prePart))
      (mergesFinalOrigin 0 prePart) suffix := by
    simpa [prePart, suffix] using hsuffix
  obtain ⟨hsize, hlocal⟩ := first_undersized_stage_after_boundary_budget hn F hsuffix'
    j hj hsuffixBound hboundary' hshortSuffix
  have hsplit : prePart ++ suffix = ms := by
    exact List.take_append_drop j ms
  have hks : layoutChainKs 0 ms j = layoutChainKs
      (mergesFinalOrigin 0 prePart) suffix 0 := by
    rw [← hsplit, ← hprefixLength]
    simpa using layoutChainKs_after_prefix 0 prePart suffix 0
  have hvs : layoutChainVs 0 ms j = layoutChainVs
      (mergesFinalOrigin 0 prePart) suffix 0 := by
    rw [← hsplit, ← hprefixLength]
    simpa using layoutChainVs_after_prefix 0 prePart suffix 0
  rw [hks, hvs]
  exact ⟨hsize, hlocal⟩

/-- The unused part of the ordinary noninitial stage budget at index `i`. -/
def laterStageSlack (origin : ZMod n) (ms : List (IntervalMerge n))
    (i : ℕ) : ℕ :=
  n + (i + 1) -
    ((rotToPort1 (layoutChainVs origin ms i) + layoutChainKs origin ms i - 1) +
      layoutChainKs origin ms i)

private theorem laterStageSlack_ge_one_of_undersized (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    {i : ℕ} (hi : i < ms.length) (hi0 : 1 ≤ i)
    (short : ms[i].kU < i + 1) :
    1 ≤ laterStageSlack 0 ms i := by
  have leg := (layoutChain_legOk (by omega) F chain i hi0 hi).2.2
  have size : layoutChainKs 0 ms i ≤ i := by
    rw [layoutChainKs_get 0 ms i hi]
    omega
  unfold laterStageSlack
  omega

private theorem boundaryStageSlack_ge (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length < n)
    (mergeBound : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    {j : ℕ} (hj : 1 ≤ j) (hcurrent : j < ms.length)
    (saturated : ms[j - 1].kU = j)
    (short : ms[j].kU < j + 1) :
    2 * j + 1 ≤ laterStageSlack 0 ms j := by
  obtain ⟨size, localCost⟩ := undersized_stage_after_saturation_budget hn F chain
    hlen mergeBound j hj hcurrent saturated short
  unfold laterStageSlack
  rw [size]
  omega

private theorem sum_range_lower_of_first (j span : ℕ) (f : ℕ → ℕ)
    (first : 2 * j + 1 ≤ f j)
    (later : ∀ q, 0 < q → q ≤ span → 1 ≤ f (j + q)) :
    2 * j + 1 + span ≤ ∑ q ∈ range (span + 1), f (j + q) := by
  induction span with
  | zero => simpa using first
  | succ span ih =>
      rw [show span.succ + 1 = (span + 1) + 1 by omega, sum_range_succ]
      have hlast := later (span + 1) (by omega) (by omega)
      have hprefix := ih (fun q hq hqspan => later q hq (by omega))
      omega

/-- Between a saturated stage and a later undersized stage, every intervening
undersized stage contributes at least one unit of replay-budget slack. The
first one contributes the stronger boundary loss `2*j+1`. -/
theorem stage_slack_sum_after_saturation (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length < n)
    (mergeBound : ∀ r (hr : r < ms.length), ms[r].kU + ms[r].kV ≤ r + 2)
    {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hi : i < ms.length)
    (saturated : ms[j - 1].kU = j)
    (shorts : ∀ r (hr : r < ms.length), j ≤ r → r ≤ i → ms[r].kU < r + 1) :
    i + j + 1 ≤
      ∑ q ∈ range (i - j + 1), laterStageSlack 0 ms (j + q) := by
  have hfirst : 2 * j + 1 ≤ laterStageSlack 0 ms j :=
    boundaryStageSlack_ge hn F chain hlen mergeBound hj (by omega) saturated
      (shorts j (by omega) le_rfl (by omega))
  have hlater : ∀ q, 0 < q → q ≤ i - j →
      1 ≤ laterStageSlack 0 ms (j + q) := by
    intro q hq hqbound
    have hrle : j + q ≤ i := by omega
    have hrlt : j + q < ms.length := hrle.trans_lt hi
    exact laterStageSlack_ge_one_of_undersized hn F chain hrlt (by omega)
      (shorts (j + q) hrlt (by omega) hrle)
  have hsum := sum_range_lower_of_first j (i - j)
    (fun r => laterStageSlack 0 ms r) hfirst hlater
  omega

/-- A defect at zero-based stage `i`, following a saturated stage and an
entire undersized interval, can occur only by paying at least `i+j+1` units
of fusion-phase slack. -/
theorem stage_index_bound_of_slack_after_saturation (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length < n)
    (mergeBound : ∀ r (hr : r < ms.length), ms[r].kU + ms[r].kV ≤ r + 2)
    {j i h : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hi : i < ms.length)
    (saturated : ms[j - 1].kU = j)
    (shorts : ∀ r (hr : r < ms.length), j ≤ r → r ≤ i → ms[r].kU < r + 1)
    (totalSlack :
      ∑ q ∈ range (i - j + 1), laterStageSlack 0 ms (j + q) ≤ h) :
    i + j + 1 ≤ h := by
  exact (stage_slack_sum_after_saturation hn F chain hlen mergeBound hj hji hi saturated
    shorts).trans totalSlack

/-- Every undersized stage has a most recent saturated predecessor. All
stages from that boundary through the chosen defect are undersized, so the
interval slack theorem applies without assuming a globally saturated prefix. -/
theorem exists_latest_saturated_boundary_before_defect
    {ms : List (IntervalMerge n)}
    (mergeBound : ∀ r (hr : r < ms.length), ms[r].kU + ms[r].kV ≤ r + 2)
    {i : ℕ} (hi : i < ms.length) (short : ms[i].kU < i + 1) :
    ∃ l, ∃ hl : l < i,
      (ms[l]'(by omega)).kU = l + 1 ∧
        ∀ r (hr : r < ms.length), l + 1 ≤ r → r ≤ i → ms[r].kU < r + 1 := by
  have hi0 : 0 < i := by
    by_contra h
    have hiEq : i = 0 := by omega
    subst i
    have hleft := (ms[0]'(by omega)).hkU0
    have hright := (ms[0]'(by omega)).hkV0
    have hbound := mergeBound 0 (by omega)
    omega
  have headSize : layoutChainKs 0 ms 0 = 1 := by
    rw [layoutChainKs_get 0 ms 0 (by omega)]
    have hleft := (ms[0]'(by omega)).hkU0
    have hright := (ms[0]'(by omega)).hkV0
    have hbound := mergeBound 0 (by omega)
    omega
  let satIndices := (range i).filter (fun r => layoutChainKs 0 ms r = r + 1)
  have hzero : 0 ∈ satIndices := by
    simp [satIndices, headSize, hi0]
  have hnonempty : satIndices.Nonempty := ⟨0, hzero⟩
  let last := satIndices.max' hnonempty
  have hlastMem : last ∈ satIndices := Finset.max'_mem _ _
  have hlastData := Finset.mem_filter.mp hlastMem
  have hlastLt : last < i := Finset.mem_range.mp hlastData.1
  have hlastSat : ms[last].kU = last + 1 := by
    simpa only [layoutChainKs_get 0 ms last (by omega)] using hlastData.2
  refine ⟨last, hlastLt, ?_, ?_⟩
  · exact hlastSat
  · intro r hr hrj hri
    have hsize : ms[r].kU ≤ r + 1 := by
      have hright := (ms[r]'hr).hkV0
      have hbound := mergeBound r hr
      omega
    have hnot : ms[r].kU ≠ r + 1 := by
      intro hsaturated
      by_cases hri' : r < i
      · have hrMem : r ∈ satIndices :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hri',
            by simpa only [layoutChainKs_get 0 ms r hr] using hsaturated⟩
        have hle : r ≤ last := Finset.le_max' _ _ hrMem
        omega
      · have : r = i := by omega
        subst r
        omega
    omega

/-- The last-saturated-stage decomposition gives an explicit defect interval.
Its total slack is at least `i+j+1`, with `j` the number of fusions already
completed at the preceding saturated boundary. -/
theorem defect_interval_slack_lower_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms : List (IntervalMerge n)}
    (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length < n)
    (mergeBound : ∀ r (hr : r < ms.length), ms[r].kU + ms[r].kV ≤ r + 2)
    {i : ℕ} (hi : i < ms.length) (short : ms[i].kU < i + 1) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ i + j + 1 ≤
      ∑ q ∈ range (i - j + 1), laterStageSlack 0 ms (j + q) := by
  obtain ⟨l, hli, saturatedAt, shorts⟩ :=
    exists_latest_saturated_boundary_before_defect mergeBound hi short
  let j := l + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hji : j ≤ i := by dsimp [j]; omega
  have saturated : ms[j - 1].kU = j := by
    simpa [j] using saturatedAt
  exact ⟨j, hj, hji,
    stage_slack_sum_after_saturation hn F chain hlen mergeBound hj hji hi saturated
      (fun r hr hrij hri => shorts r hr (by omega) hri)⟩

def fusionStageAllowance (n i : ℕ) : ℕ :=
  if i = 0 then n else n + i + 1

def fusionStageCost (origin : ZMod n) (ms : List (IntervalMerge n)) (i : ℕ) : ℕ :=
  (rotToPort1 (layoutChainVs origin ms i) + layoutChainKs origin ms i - 1) +
    layoutChainKs origin ms i

def fusionStageSlack (origin : ZMod n) (ms : List (IntervalMerge n)) (i : ℕ) : ℕ :=
  fusionStageAllowance n i - fusionStageCost origin ms i

private theorem sum_stage_rotation_allowance (n j : ℕ) (hj : 1 ≤ j) :
    (∑ i ∈ range j, if i = 0 then n - 1 else n) =
      (n - 1) + n * (j - 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
      rw [Finset.sum_range_succ]
      by_cases hj0 : j = 0
      · subst j
        simp
      · have hj' : 1 ≤ j := by omega
        have hrec := ih hj'
        rw [if_neg hj0, hrec, Nat.succ_sub_one]
        have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj'
        have hmul : n * (j - 1) + n = n * j := by
          calc
            n * (j - 1) + n = n * Nat.succ (j - 1) := by rw [Nat.mul_succ]
            _ = n * j := by rw [Nat.succ_eq_add_one, hsub]
        nlinarith

private theorem sum_succ_index (j : ℕ) :
    (∑ i ∈ range j, (i + 1)) = j * (j + 1) / 2 := by
  by_cases hj0 : j = 0
  · simp [hj0]
  have hj : 1 ≤ j := by omega
  have hid := Finset.sum_range_id j
  have hones : (∑ i ∈ range j, (1 : ℕ)) = j := by simp
  have hsum :
      (∑ i ∈ range j, (i + 1)) =
        (∑ i ∈ range j, i) + j := by
    calc
      (∑ i ∈ range j, (i + 1)) =
          (∑ i ∈ range j, i) + (∑ i ∈ range j, (1 : ℕ)) := by
            rw [← Finset.sum_add_distrib]
      _ = _ := by rw [hones]
  have heven : Even (j * (j - 1)) := Nat.even_mul_pred_self j
  have hdiv := Nat.mul_div_cancel' heven.two_dvd
  have hdiv' : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
    have heven' : Even (j * (j + 1)) := by
      simpa [Nat.succ_sub_one, mul_comm] using Nat.even_mul_pred_self (j + 1)
    exact Nat.mul_div_cancel' heven'.two_dvd
  rw [hsum, hid]
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  nlinarith

private theorem sum_stage_allowance (j : ℕ) (hj : 1 ≤ j) :
    (∑ i ∈ range j, fusionStageAllowance n i) =
      (n - 1) + n * (j - 1) + j * (j + 1) / 2 := by
  rw [show (fun i => fusionStageAllowance n i) =
    fun i => (if i = 0 then n - 1 else n) + (i + 1) by
      funext i
      by_cases h : i = 0
      · subst i
        simp [fusionStageAllowance]
        exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).symm
      · simp [fusionStageAllowance, h, Nat.add_assoc]]
  rw [sum_add_distrib, sum_stage_rotation_allowance n j hj, sum_succ_index]

private theorem fusion_stage_cost_sum (origin : ZMod n) (ms : List (IntervalMerge n))
    (_chain : LayoutChain F (singletonExecution n) 0 ms) (j : ℕ)
    (hlen : ms.length = j) :
    (∑ i ∈ range j, fusionStageCost origin ms i) =
      (layoutChainWord origin ms).length := by
  rw [layoutChainWord_length_eq_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ms.length := by
    rw [hlen]
    exact Finset.mem_range.mp hi
  unfold fusionStageCost
  exact (stageWordFrom_length_leg_k (layoutChainVs origin ms i)
    (layoutChainKs_spec origin ms i hi').1).symm

theorem fusion_stage_slack_ledger (hn : 3 ≤ n) (F : Finset (ZMod n))
    {ms : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 ms)
    (j : ℕ) (hlen : ms.length = j) (hj : 1 ≤ j)
    (mergeBound : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2) :
    (∀ i, i < j → fusionStageCost 0 ms i ≤ fusionStageAllowance n i) ∧
      (∑ i ∈ range j, fusionStageSlack 0 ms i) +
          (layoutChainWord 0 ms).length =
        (n - 1) + n * (j - 1) + j * (j + 1) / 2 := by
  have pointwise : ∀ i, i < j →
      fusionStageSlack 0 ms i + fusionStageCost 0 ms i =
        fusionStageAllowance n i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      have hidx : 0 < ms.length := by omega
      have hsize : ms[0].kU = 1 := by
        have hl := (ms[0]'hidx).hkU0
        have hr := (ms[0]'hidx).hkV0
        have hb := mergeBound 0 hidx
        omega
      have hleg : rotToPort1 (layoutChainVs 0 ms 0) + layoutChainKs 0 ms 0 - 1 ≤ n - 1 := by
        have hs := layoutChainKs_get 0 ms 0 hidx
        have hr := rotToPort1_lt (layoutChainVs 0 ms 0)
        rw [hs, hsize]
        omega
      have hks : layoutChainKs 0 ms 0 = 1 := by
        rw [layoutChainKs_get 0 ms 0 hidx, hsize]
      have hcost : fusionStageCost 0 ms 0 ≤ fusionStageAllowance n 0 := by
        have hrot :
            rotToPort1 (layoutChainVs 0 ms 0) + 1 - 1 ≤ n - 1 := by
          have hlt := rotToPort1_lt (layoutChainVs 0 ms 0)
          omega
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have hcost' :
            (rotToPort1 (layoutChainVs 0 ms 0) + 1 - 1) + 1 ≤ n := by
          omega
        simpa [fusionStageCost, fusionStageAllowance, hks] using hcost'
      unfold fusionStageSlack
      exact Nat.sub_add_cancel hcost
    · have hiPos : 1 ≤ i := by omega
      have hi' : i < ms.length := by omega
      have hleg : rotToPort1 (layoutChainVs 0 ms i) + layoutChainKs 0 ms i - 1 ≤ n :=
        (layoutChain_legOk (by omega) F chain i hiPos hi').2.2
      have hsize : layoutChainKs 0 ms i ≤ i + 1 := by
        rw [layoutChainKs_get 0 ms i hi']
        have hb := mergeBound i hi'
        have hr := (ms[i]'hi').hkV0
        omega
      have hcost : fusionStageCost 0 ms i ≤ fusionStageAllowance n i := by
        unfold fusionStageCost fusionStageAllowance
        simp only [if_neg hi0]
        omega
      unfold fusionStageSlack
      exact Nat.sub_add_cancel hcost
  have hsum :
      (∑ i ∈ range j, fusionStageSlack 0 ms i) +
        (∑ i ∈ range j, fusionStageCost 0 ms i) =
        ∑ i ∈ range j, fusionStageAllowance n i := by
    rw [← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact pointwise i (Finset.mem_range.mp hi)
  refine ⟨?_, ?_⟩
  · intro i hi
    have := pointwise i hi
    omega
  · rw [fusion_stage_cost_sum 0 ms chain j hlen, sum_stage_allowance j hj] at hsum
    exact hsum

/-- Any object close to the joint radius has only a bounded combined deficit
across its canonical chronological fusion stages and finishing schedule.
The constructed representative may use different intermediate placements
from the original history, while `SameJointObject` preserves its log and
literal endpoint. -/
theorem near_extremal_canonical_slack_witness (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (k s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n)
    (hrank : packetRank (run F (singletonExecution n) word).placed = s)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    ∃ (ms : List (IntervalMerge n)) (schedule : FlowFinishSchedule n),
      LayoutChain F (singletonExecution n) 0 ms ∧
      ms.length = n - s ∧
      FlowFinishBudget n s schedule ∧
      (∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2) ∧
      SameJointObject F (layoutChainWord 0 ms ++ schedule.word) word ∧
      (∀ ride ∈ schedule.rides, ride.f ≤ n - s) ∧
      (∑ i ∈ range (n - s), fusionStageSlack 0 ms i) +
          (s * (n - 1) + (s - 1) * (n - s) - schedule.word.length) ≤
        k + 1 - s * (s + 1) / 2 := by
  obtain ⟨ms, schedule, chain, hlen, mergeBound, same, _noFusions, budget, cap⟩ :=
    chronologicalLayout_with_finish hn F word
  rw [hrank] at hlen budget cap
  have hj : 1 ≤ n - s := by omega
  have hjn : n - s < n := by omega
  have ledger := fusion_stage_slack_ledger hn F chain (n - s) hlen hj mergeBound
  let layout := layoutChainWord (0 : ZMod n) ms
  let finishBudget := s * (n - 1) + (s - 1) * (n - s)
  have hfinish : schedule.word.length ≤ finishBudget := by
    exact flowFinishSchedule_length_le_budget s schedule budget
  have hbudgetIdentity :
      ((n - 1) + n * (n - s - 1) + (n - s) * (n - s + 1) / 2) +
        finishBudget = M n s := by
    have hpacked := packed_cost_eq (n := n) (n - s) hj hjn
    dsimp [finishBudget] at hpacked ⊢
    have hsub : n - (n - s) = s := by omega
    rw [hsub] at hpacked
    calc
      (n - 1) + n * (n - s - 1) + (n - s) * (n - s + 1) / 2 +
          (s * (n - 1) + (s - 1) * (n - s)) =
        (n - 1) + n * (n - s - 1) + s * (n - 1) +
          ((n - s) * (n - s + 1) / 2 + (n - s) * (s - 1)) := by
            rw [Nat.mul_comm (s - 1) (n - s)]
            ac_rfl
      _ = M n s := hpacked
  have hM : M n s = R n + 1 - s * (s + 1) / 2 := by
    rfl
  have hrepLower : R n - k ≤ layout.length + schedule.word.length := by
    have h := lower (layout ++ schedule.word) same
    simpa [layout, List.length_append] using h
  refine ⟨ms, schedule, chain, hlen, budget, mergeBound, same, cap, ?_⟩
  have hstage :
      (∑ i ∈ range (n - s), fusionStageSlack 0 ms i) + layout.length =
        (n - 1) + n * (n - s - 1) + (n - s) * (n - s + 1) / 2 := by
    simpa [layout] using ledger.2
  omega

/-- The combined deficit bound with just the data needed for localization. -/
theorem near_extremal_canonical_slack_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (k s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n)
    (hrank : packetRank (run F (singletonExecution n) word).placed = s)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    ∃ (ms : List (IntervalMerge n)) (schedule : FlowFinishSchedule n),
      LayoutChain F (singletonExecution n) 0 ms ∧
      ms.length = n - s ∧
      FlowFinishBudget n s schedule ∧
      (∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2) ∧
      (∑ i ∈ range (n - s), fusionStageSlack 0 ms i) +
          (s * (n - 1) + (s - 1) * (n - s) - schedule.word.length) ≤
        k + 1 - s * (s + 1) / 2 := by
  obtain ⟨ms, schedule, chain, hlen, budget, mergeBound, _, _, htotal⟩ :=
    near_extremal_canonical_slack_witness hn F word k s hs hsn hrank lower
  exact ⟨ms, schedule, chain, hlen, budget, mergeBound, htotal⟩

private theorem shifted_range_sum_le_prefix (f : ℕ → ℕ) (a b : ℕ) :
    (∑ q ∈ range b, f (a + q)) ≤ ∑ i ∈ range (a + b), f i := by
  induction b with
  | zero => simp
  | succ b ih =>
      simp only [Nat.add_succ, Finset.sum_range_succ]
      exact Nat.add_le_add_right ih _

private theorem shifted_range_sum_le_total (f : ℕ → ℕ) (a b total : ℕ)
    (h : a + b ≤ total) :
    (∑ q ∈ range b, f (a + q)) ≤ ∑ i ∈ range total, f i := by
  apply le_trans (shifted_range_sum_le_prefix f a b)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => Nat.zero_le _)

private theorem laterStageSlack_eq_fusionStageSlack
    (ms : List (IntervalMerge n)) {i : ℕ} (hi : 1 ≤ i) :
    laterStageSlack 0 ms i = fusionStageSlack 0 ms i := by
  unfold laterStageSlack fusionStageSlack fusionStageCost fusionStageAllowance
  simp [show i ≠ 0 by omega, Nat.add_assoc]

/-- A fixed chronological layout with total fusion slack at most `h` has
only saturated stages at indices `i` with `h < i + 2`. -/
theorem layoutChain_stage_saturated_of_slack_le (hn : 3 ≤ n) (F : Finset (ZMod n))
    {ms : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 ms)
    (hlen : ms.length < n)
    (mergeBound : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    {h : ℕ} (hstageTotal : (∑ i ∈ range ms.length, fusionStageSlack 0 ms i) ≤ h)
    (i : ℕ) (hi : i < ms.length) (hcut : h < i + 2) : ms[i].kU = i + 1 := by
  have hsize : ms[i].kU ≤ i + 1 := by
    have hv := ms[i].hkV0
    have hm := mergeBound i hi
    omega
  by_contra hnot
  have hshort : ms[i].kU < i + 1 := by omega
  obtain ⟨j, hj, hji, hinterval⟩ :=
    defect_interval_slack_lower_bound hn F chain hlen mergeBound hi hshort
  have hintervalBound : j + (i - j + 1) ≤ ms.length := by omega
  have hintervalLe :
      (∑ q ∈ range (i - j + 1), laterStageSlack 0 ms (j + q)) ≤
        ∑ r ∈ range ms.length, fusionStageSlack 0 ms r := by
    have hshift := shifted_range_sum_le_total
      (fun r => fusionStageSlack 0 ms r) j (i - j + 1) ms.length hintervalBound
    have heq :
        (∑ q ∈ range (i - j + 1), laterStageSlack 0 ms (j + q)) =
          ∑ q ∈ range (i - j + 1), fusionStageSlack 0 ms (j + q) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [laterStageSlack_eq_fusionStageSlack ms (by omega)]
    rw [heq]
    exact hshift
  have hbound := hinterval.trans (hintervalLe.trans hstageTotal)
  omega

/-- Every undersized merge in a near-extremal canonical layout lies before
zero-based stage `h - 1`, where `h` is the rank-adjusted deficit. -/
theorem near_extremal_stage_saturated_after_cut (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (k s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n)
    (hrank : packetRank (run F (singletonExecution n) word).placed = s)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    ∃ ms : List (IntervalMerge n),
      LayoutChain F (singletonExecution n) 0 ms ∧
      ∃ hlen : ms.length = n - s,
        (∀ i, (hi : i < n - s) → k + 1 - s * (s + 1) / 2 < i + 2 →
          (ms[i]'(by rw [hlen]; exact hi)).kU = i + 1) := by
  obtain ⟨ms, schedule, chain, hlen, _budget, mergeBound, htotal⟩ :=
    near_extremal_canonical_slack_bound hn F word k s hs hsn hrank lower
  have hstageTotal : (∑ i ∈ range ms.length, fusionStageSlack 0 ms i) ≤
      k + 1 - s * (s + 1) / 2 := by
    rw [hlen]
    exact (Nat.le_add_right _ _).trans htotal
  exact ⟨ms, chain, hlen, fun i hi hcut =>
    layoutChain_stage_saturated_of_slack_le hn F chain (by omega) mergeBound hstageTotal
      i (by omega) hcut⟩

omit [NeZero n] in
private theorem rotToPort1_natCast_interval (x : ℕ) (hx : 2 ≤ x) (hxn : x ≤ n) :
    rotToPort1 (x : ZMod n) = n + 1 - x := by
  have hcast : (1 : ZMod n) - (x : ZMod n) = ((n + 1 - x : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega : x ≤ n + 1)]
    push_cast
    simp
  rw [rotToPort1, hcast, ZMod.val_natCast_of_lt]
  omega

private theorem layoutChainVs_get (origin : ZMod n) :
    ∀ (ms : List (IntervalMerge n)) i (hi : i < ms.length),
      layoutChainVs origin ms i =
        (ms.get ⟨i, hi⟩).target (mergesFinalOrigin origin (ms.take i))
  | [], _, hi => by cases hi
  | m :: rest, i, hi => by
      cases i with
      | zero => simp [layoutChainVs, mergesFinalOrigin]
      | succ i =>
          simp only [layoutChainVs, Nat.succ_ne_zero, if_false,
            Nat.succ_sub_one]
          have hrest : i < rest.length := by simpa using hi
          have htake : (m :: rest).take (i + 1) = m :: rest.take i := by simp
          rw [htake, mergesFinalOrigin]
          simp only [List.get_cons_succ]
          exact layoutChainVs_get m.a rest i hrest

/-- A parked packet starting after the occupied anchor cannot wrap across
that anchor. The corridor clause of `StrongParked` rules out the wrap. -/
private theorem StrongParked.offset_add_size_le
    {P : Placement n (Finset (ZMod n))} {origin q : ZMod n}
    {B : Finset (ZMod n)} {k : ℕ}
    (parked : StrongParked P origin) (occupied : P 0 ≠ none)
    (atSite : P q = some B) (hk : 0 < k) (hkn : k ≤ n)
    (block : B = cyclicInterval (origin + q) k) :
    q.val + k ≤ n := by
  by_cases hq : q.val = 0
  · omega
  have hqpos : 1 ≤ q.val := by omega
  have hqLt := ZMod.val_lt q
  by_contra hwrap
  have hindex : 1 ≤ n - q.val := by omega
  have hindexLt : n - q.val < k := by omega
  have hsite : q + ((n - q.val : ℕ) : ZMod n) = 0 := by
    have hqcast : (q.val : ZMod n) = q := ZMod.natCast_zmod_val q
    have hsub : ((n - q.val : ℕ) : ZMod n) = -(q.val : ZMod n) := by
      rw [Nat.cast_sub (by omega : q.val ≤ n)]
      simp
    calc
      q + ((n - q.val : ℕ) : ZMod n) =
      (q.val : ZMod n) + ((n - q.val : ℕ) : ZMod n) := by
        exact congrArg (fun z : ZMod n => z + ((n - q.val : ℕ) : ZMod n)) hqcast.symm
      _ = 0 := by rw [hsub]; abel
  have hempty := parked.2 q B k atSite hk hkn block (n - q.val) hindex hindexLt
  have hzero : P 0 = none := by simpa [hsite] using hempty
  exact occupied hzero

/-- The circular rotation budget controls the source-site offset of a named
left parent. If the packet starts at the occupied anchor, the bound is
immediate. Otherwise its interval cannot wrap across the anchor. -/
private theorem offset_le_phase_room (q : ZMod n) (k : ℕ)
    (hk : 0 < k) (hkn : k < n) (hqk : q.val + k ≤ n) :
    q.val + rotToPort1 (q + (k : ZMod n)) + k ≤ n + 1 := by
  by_cases hq : q = 0
  · subst q
    by_cases hk1 : k = 1
    · subst k
      simp [rotToPort1]
    · have hk2 : 2 ≤ k := by omega
      have hkle : k ≤ n := by omega
      rw [show (0 : ZMod n) + (k : ZMod n) = (k : ZMod n) by simp]
      rw [rotToPort1_natCast_interval k hk2 hkle]
      have hzero : (0 : ZMod n).val = 0 := by simp
      rw [hzero]
      omega
  · have hqpos : 1 ≤ q.val := by
      have hz : q.val ≠ 0 := by
        intro hz
        apply hq
        rw [← ZMod.natCast_zmod_val q, hz]
        simp
      omega
    let x := q.val + k
    by_cases hx : x = n
    · have htarget : q + (k : ZMod n) = 0 := by
        have hqcast : (q.val : ZMod n) = q := ZMod.natCast_zmod_val q
        calc
          q + (k : ZMod n) = (q.val : ZMod n) + (k : ZMod n) := by
            exact congrArg (fun z : ZMod n => z + (k : ZMod n)) hqcast.symm
          _ = ((q.val + k : ℕ) : ZMod n) := by rw [Nat.cast_add]
          _ = 0 := by rw [show q.val + k = n by simpa [x] using hx]; simp
      rw [htarget]
      have hsum : q.val + k = n := by simpa [x] using hx
      have hqLt : q.val < n := ZMod.val_lt q
      have hn2 : 1 < n := by omega
      have hvalOne : (1 : ZMod n).val = 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_eq_of_lt hn2
      simp [rotToPort1, hvalOne]
      omega
    · have hxlt : x < n := by
        have hle := hqk
        dsimp [x] at *
        omega
      have htarget : q + (k : ZMod n) = (x : ZMod n) := by
        have hqcast : (q.val : ZMod n) = q := ZMod.natCast_zmod_val q
        dsimp [x]
        calc
          q + (k : ZMod n) = (q.val : ZMod n) + (k : ZMod n) := by
            exact congrArg (fun z : ZMod n => z + (k : ZMod n)) hqcast.symm
          _ = ((q.val + k : ℕ) : ZMod n) := by rw [Nat.cast_add]
      have hx2 : 2 ≤ x := by dsimp [x]; omega
      rw [htarget, rotToPort1_natCast_interval x hx2 (by omega)]
      dsimp [x]
      omega

omit [NeZero n] in
/-- Once a parked packet geometry gives the phase-room estimate, its source
offset is covered by the later fusion-stage slack. -/
theorem offset_le_fusion_stage_slack (i k : ℕ) (q target : ZMod n)
    (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hphase : q.val + rotToPort1 target + k ≤ n + 1)
    (hsize : k ≤ i + 1) :
    q.val ≤ n + i + 1 - ((rotToPort1 target + k - 1) + k) := by
  omega

/-- At every later fusion stage, the source-site offset of the left parent
is bounded by that stage's unused radius budget. -/
theorem merge_offset_le_stage_slack (F : Finset (ZMod n))
    {ms : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 ms)
    (mergeBound : ∀ r (hr : r < ms.length),
      (ms.get ⟨r, hr⟩).kU + (ms.get ⟨r, hr⟩).kV ≤ r + 2)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i < ms.length) :
    ((ms.get ⟨i, hi'⟩).a - mergesFinalOrigin 0 (ms.take i)).val ≤
      fusionStageSlack 0 ms i := by
  let pre := ms.take i
  let suffix := ms.drop i
  let m := ms.get ⟨i, hi'⟩
  let q := m.a - mergesFinalOrigin 0 pre
  let source := run F (singletonExecution n) (layoutChainWord 0 pre)
  have hdrop := chain.drop F i
  have hdrop' : LayoutChain F source (mergesFinalOrigin 0 pre) suffix := by
    simpa [pre, suffix, source] using hdrop
  have hhead : suffix = m :: ms.drop (i + 1) := by
    dsimp [suffix, m]
    exact (List.cons_get_drop_succ (n := ⟨i, hi'⟩) (l := ms)).symm
  rw [hhead] at hdrop'
  cases hdrop' with
  | cons parked occupied hU _hV _tail =>
      have hU' : source.placed q = some (cyclicInterval m.a m.kU) := by
        simpa [source, q, pre, m, IntervalMerge.U] using hU
      have hblock : cyclicInterval m.a m.kU =
          cyclicInterval (mergesFinalOrigin 0 pre + q) m.kU := by
        congr 1
        dsimp [q]
        ring
      have hnoWrap := parked.offset_add_size_le occupied hU' m.hkU0
        (Nat.le_of_lt m.hkUn) hblock
      have htarget : layoutChainVs 0 ms i = q + (m.kU : ZMod n) := by
        rw [layoutChainVs_get 0 ms i hi']
        change m.target (mergesFinalOrigin 0 pre) = _
        rfl
      have hphase := offset_le_phase_room q m.kU m.hkU0 m.hkUn hnoWrap
      have hsize : m.kU ≤ i + 1 := by
        have hright := m.hkV0
        have hb : m.kU + m.kV ≤ i + 2 := mergeBound i hi'
        omega
      have hks : layoutChainKs 0 ms i = m.kU := layoutChainKs_get 0 ms i hi'
      change q.val ≤ fusionStageSlack 0 ms i
      unfold fusionStageSlack fusionStageAllowance fusionStageCost
      rw [if_neg (by omega), htarget, hks]
      exact offset_le_fusion_stage_slack i m.kU q _ hi m.hkU0 hphase hsize

/-- A near-extremal canonical fusion schedule has a bounded first-stage
phase code and bounded source offsets at every later stage. Each value is at
most the total radius deficit allowance, independently of the ring size. -/
theorem near_extremal_stage_codes_bounded (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (k s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n)
    (hrank : packetRank (run F (singletonExecution n) word).placed = s)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    ∃ ms : List (IntervalMerge n),
      LayoutChain F (singletonExecution n) 0 ms ∧
      ms.length = n - s ∧
      fusionStageSlack 0 ms 0 ≤ k + 1 - s * (s + 1) / 2 ∧
      ∀ i (_hi : 1 ≤ i) (hi' : i < ms.length),
        ((ms.get ⟨i, hi'⟩).a - mergesFinalOrigin 0 (ms.take i)).val ≤
          k + 1 - s * (s + 1) / 2 := by
  obtain ⟨ms, schedule, chain, hlen, _budget, mergeBound, htotal⟩ :=
    near_extremal_canonical_slack_bound hn F word k s hs hsn hrank lower
  let j := n - s
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsum :
      (∑ i ∈ range j, fusionStageSlack 0 ms i) ≤
        k + 1 - s * (s + 1) / 2 := by
    dsimp [j] at htotal ⊢
    omega
  have hstage (i : ℕ) (hi : i < j) :
      fusionStageSlack 0 ms i ≤
        ∑ r ∈ range j, fusionStageSlack 0 ms r :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have hfirst : fusionStageSlack 0 ms 0 ≤ k + 1 - s * (s + 1) / 2 := by
    exact (hstage 0 (by omega)).trans hsum
  refine ⟨ms, chain, ?_, hfirst, ?_⟩
  · exact hlen
  · intro i hi hi'
    have hidx : i < j := by simpa [j, hlen] using hi'
    have hoffset := merge_offset_le_stage_slack F chain mergeBound hi hi'
    exact hoffset.trans ((hstage i hidx).trans hsum)

end FusionLogEn
