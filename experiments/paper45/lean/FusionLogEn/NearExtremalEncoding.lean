import FusionLogEn.NearExtremalLocalization

/-! # Deficit encoding of near-extremal joint objects -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay Finset
open RadiusArith

variable {n : ℕ} [NeZero n]

/-- A finishing ride's missing pulls and missing rotations. -/
def FlowRide.deficitPair (r : FlowRide n) (j : ℕ) : ℕ × ℕ :=
  (j - r.f, n - 1 - r.pCount)

/-- The padded ride deficits, followed by the final phase deficit. A padded
pair has first coordinate `j` and decodes to an empty word. -/
def FlowFinishSchedule.deficitCode (σ : FlowFinishSchedule n) (s j : ℕ) : List ℕ :=
  ((σ.rides.map (fun r => r.deficitPair j) ++
    List.replicate (s - 1 - σ.rides.length) (j, n - 1)).flatMap
      (fun p => [p.1, p.2])) ++ [n - 1 - σ.finalRot]

private theorem flatten_pairs_length (ps : List (ℕ × ℕ)) :
    (ps.flatMap (fun p => [p.1, p.2])).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega

omit [NeZero n] in
theorem FlowFinishSchedule.deficitCode_length (σ : FlowFinishSchedule n) (s j : ℕ)
    (budget : FlowFinishBudget n s σ) :
    (σ.deficitCode s j).length = 2 * (s - 1) + 1 := by
  simp only [FlowFinishSchedule.deficitCode, List.length_append, flatten_pairs_length,
    List.length_map, List.length_replicate, List.length_cons, List.length_nil]
  have := budget.hcard
  omega

private theorem ride_deficits_sum_add_length (rides : List (FlowRide n)) (j : ℕ)
    (cap : ∀ r ∈ rides, r.f ≤ j) (legs : ∀ r ∈ rides, r.pCount ≤ n - 1) :
    ((rides.map (fun r => r.deficitPair j)).flatMap (fun p => [p.1, p.2])).sum +
      (rides.flatMap FlowRide.word).length = rides.length * (j + (n - 1)) := by
  induction rides with
  | nil => simp
  | cons r rest ih =>
      have hrest := ih (fun r hr => cap r (List.Mem.tail _ hr))
        (fun r hr => legs r (List.Mem.tail _ hr))
      have hpoint : (r.deficitPair j).1 + (r.deficitPair j).2 + r.word.length =
          j + (n - 1) := by
        have hf : r.f ≤ j := cap r (List.Mem.head _)
        have hp : r.pCount ≤ n - 1 := legs r (List.Mem.head _)
        simp only [FlowRide.deficitPair, r.length_eq, FlowRide.dCount]
        omega
      simp only [List.map_cons, List.flatMap_cons, List.length_cons, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, List.length_append, Nat.succ_mul]
      omega

private theorem padding_sum (m j rotations : ℕ) :
    ((List.replicate m (j, rotations)).flatMap (fun p => [p.1, p.2])).sum =
      m * (j + rotations) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [List.replicate_succ, List.flatMap_cons, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, ih, Nat.succ_mul]
      omega

/-- The sum of all code entries is the exact unused finishing-word budget. -/
theorem FlowFinishSchedule.deficitCode_sum (σ : FlowFinishSchedule n) (s : ℕ)
    (budget : FlowFinishBudget n s σ)
    (cap : ∀ r ∈ σ.rides, r.f ≤ n - s) :
    (σ.deficitCode s (n - s)).sum =
      s * (n - 1) + (s - 1) * (n - s) - σ.word.length := by
  have hride := ride_deficits_sum_add_length σ.rides (n - s) cap budget.hlegs
  have hphase := Nat.sub_add_cancel budget.hfin
  have hslots := Nat.add_sub_of_le budget.hcard
  have htotal : σ.rides.length * (n - s + (n - 1)) +
      (s - 1 - σ.rides.length) * (n - s + (n - 1)) + (n - 1) =
        s * (n - 1) + (s - 1) * (n - s) := by
    rw [← Nat.add_mul, hslots, Nat.mul_add]
    have hs := Nat.sub_add_cancel budget.hs
    conv_rhs => rw [← hs]
    simp only [Nat.add_mul, one_mul]
    rw [hs]
    omega
  simp only [FlowFinishSchedule.deficitCode, FlowFinishSchedule.word, List.flatMap_append,
    List.sum_append, padding_sum, List.sum_cons, List.sum_nil, add_zero, List.length_append,
    pWord_length]
  omega

private def decodeRide (n j pulls rotations : ℕ) : List Letter :=
  let f := j - pulls
  if f = 0 then [] else pWord (n - 1 - rotations - (f - 1)) ++ rideWord f

private def decodeFinish (n j : ℕ) : List ℕ → List Letter
  | [] => []
  | [phase] => pWord (n - 1 - phase)
  | pulls :: rotations :: rest => decodeRide n j pulls rotations ++ decodeFinish n j rest

omit [NeZero n] in
private theorem decodeFinish_flatMap (j phase : ℕ) (pairs : List (ℕ × ℕ)) :
    decodeFinish n j ((pairs.flatMap (fun p => [p.1, p.2])) ++ [phase]) =
      pairs.flatMap (fun p => decodeRide n j p.1 p.2) ++ pWord (n - 1 - phase) := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        decodeFinish, ih]

omit [NeZero n] in
private theorem decodeRide_deficitPair (r : FlowRide n) (j : ℕ)
    (cap : r.f ≤ j) (leg : r.pCount ≤ n - 1) :
    decodeRide n j (r.deficitPair j).1 (r.deficitPair j).2 = r.word := by
  have hf : j - (j - r.f) = r.f := by omega
  have hp : n - 1 - (n - 1 - r.pCount) = r.pCount := by omega
  have hrot : n - 1 - (n - 1 - r.pCount) - (r.f - 1) = r.rot := by
    rw [hp]
    simp [FlowRide.pCount]
  have hpos : r.f ≠ 0 := by have := r.hf0; omega
  change (if j - (j - r.f) = 0 then [] else
      pWord (n - 1 - (n - 1 - r.pCount) - (j - (j - r.f) - 1)) ++
        rideWord (j - (j - r.f))) = r.word
  rw [hf, if_neg hpos, hrot]
  rfl

omit [NeZero n] in
private theorem decodeFinish_deficitCode (σ : FlowFinishSchedule n) (s j : ℕ)
    (budget : FlowFinishBudget n s σ) (cap : ∀ r ∈ σ.rides, r.f ≤ j) :
    decodeFinish n j (σ.deficitCode s j) = σ.word := by
  unfold FlowFinishSchedule.deficitCode FlowFinishSchedule.word
  rw [decodeFinish_flatMap, List.flatMap_append, List.flatMap_map]
  have hphase : n - 1 - (n - 1 - σ.finalRot) = σ.finalRot := by
    have := budget.hfin
    omega
  have hpads (m : ℕ) :
      (List.replicate m (j, n - 1)).flatMap (fun p => decodeRide n j p.1 p.2) = [] := by
    induction m with
    | zero => rfl
    | succ m => simp [decodeRide]
  have hreal : ∀ rides : List (FlowRide n),
      (∀ r ∈ rides, r.f ≤ j) → (∀ r ∈ rides, r.pCount ≤ n - 1) →
        (List.map (fun r => decodeRide n j (r.deficitPair j).1 (r.deficitPair j).2)
          rides).flatten = (rides.map FlowRide.word).flatten := by
    intro rides
    induction rides with
    | nil => simp
    | cons r rest ih =>
        intro hcap hlegs
        have hr := decodeRide_deficitPair r j (hcap r (List.Mem.head _))
          (hlegs r (List.Mem.head _))
        have htail := ih (fun x hx => hcap x (List.Mem.tail _ hx))
          (fun x hx => hlegs x (List.Mem.tail _ hx))
        simp [hr, htail]
  rw [hpads, List.append_nil, hphase]
  have hr := hreal σ.rides cap budget.hlegs
  simp only [List.flatten_eq_flatMap, List.flatMap_map] at hr
  change σ.rides.flatMap (fun r => decodeRide n j (r.deficitPair j).1 (r.deficitPair j).2) =
    σ.rides.flatMap FlowRide.word at hr
  rw [hr]

omit [NeZero n] in
/-- Equal finishing deficit codes give identical raw finishing words. -/
theorem FlowFinishSchedule.word_eq_of_deficitCode_eq {σ τ : FlowFinishSchedule n} {s j : ℕ}
    (budσ : FlowFinishBudget n s σ) (budτ : FlowFinishBudget n s τ)
    (capσ : ∀ r ∈ σ.rides, r.f ≤ j) (capτ : ∀ r ∈ τ.rides, r.f ≤ j)
    (h : σ.deficitCode s j = τ.deficitCode s j) : σ.word = τ.word := by
  rw [← decodeFinish_deficitCode σ s j budσ capσ, ← decodeFinish_deficitCode τ s j budτ capτ, h]

/-! ## Reconstruction of the chronological fusion prefix -/

/-- The source offset identifies both ordered parents in the current layout. -/
theorem intervalMerge_eq_of_same_source_offset
    {P : Placement n (Finset (ZMod n))} {origin : ZMod n} {m t : IntervalMerge n}
    (offset : m.a - origin = t.a - origin)
    (leftM : P (m.a - origin) = some m.U)
    (rightM : P (m.a - origin + (m.kU : ZMod n)) = some m.V)
    (leftT : P (t.a - origin) = some t.U)
    (rightT : P (t.a - origin + (t.kU : ZMod n)) = some t.V) : m = t := by
  have start : m.a = t.a := by
    simpa only [sub_add_cancel] using congrArg (· + origin) offset
  rw [offset] at leftM
  have left := congrArg Finset.card (Option.some.inj (leftM.symm.trans leftT))
  rw [IntervalMerge.U, IntervalMerge.U, cyclicInterval_card _ m.hkUn.le,
    cyclicInterval_card _ t.hkUn.le] at left
  rw [offset, left] at rightM
  have right := congrArg Finset.card (Option.some.inj (rightM.symm.trans rightT))
  have mV : m.kV ≤ n := Nat.le_trans (Nat.le_add_left _ _) m.hsum
  have tV : t.kV ≤ n := Nat.le_trans (Nat.le_add_left _ _) t.hsum
  rw [IntervalMerge.V, IntervalMerge.V, cyclicInterval_card _ mV,
    cyclicInterval_card _ tV] at right
  cases m
  cases t
  simp_all

private theorem merge_eq_of_take_eq_of_offset_eq (F : Finset (ZMod n))
    {ms ts : List (IntervalMerge n)}
    (cm : LayoutChain F (singletonExecution n) 0 ms)
    (ct : LayoutChain F (singletonExecution n) 0 ts)
    {i : ℕ} (hm : i < ms.length) (ht : i < ts.length)
    (prefixEq : ms.take i = ts.take i)
    (offset : ms[i].a - mergesFinalOrigin 0 (ms.take i) =
      ts[i].a - mergesFinalOrigin 0 (ts.take i)) : ms[i] = ts[i] := by
  have leftM := (cm.parents_at F i hm).1
  have rightM := (cm.parents_at F i hm).2
  have leftT := (ct.parents_at F i ht).1
  have rightT := (ct.parents_at F i ht).2
  rw [← prefixEq] at leftT rightT offset
  exact intervalMerge_eq_of_same_source_offset offset leftM rightM leftT rightT

/-- The first digit records phase slack. Later digits record source offsets. -/
def fusionPrefixDigit (ms : List (IntervalMerge n)) (i : ℕ) : ℕ :=
  if i = 0 then fusionStageSlack 0 ms 0
  else
    match ms[i]? with
    | some m => (m.a - mergesFinalOrigin 0 (ms.take i)).val
    | none => 0

def fusionPrefixCode (ms : List (IntervalMerge n)) (L : ℕ) : List ℕ :=
  List.ofFn fun i : Fin L => fusionPrefixDigit ms i

@[simp] theorem fusionPrefixCode_length (ms : List (IntervalMerge n)) (L : ℕ) :
    (fusionPrefixCode ms L).length = L := List.length_ofFn

private theorem first_stage_slack_eq (ms : List (IntervalMerge n))
    (h : 0 < ms.length) (size : ms[0].kU + ms[0].kV ≤ 2) :
    fusionStageSlack 0 ms 0 = n - 1 - (-ms[0].a).val := by
  cases ms with
  | nil => simp at h
  | cons m ms =>
      have hk : m.kU = 1 := by
        have := m.hkU0
        have := m.hkV0
        change m.kU + m.kV ≤ 2 at size
        omega
      have target : 1 - m.target 0 = -m.a := by
        simp only [IntervalMerge.target, sub_zero, hk, Nat.cast_one]
        ring
      simp only [fusionStageSlack, fusionStageAllowance, fusionStageCost, layoutChainVs,
        layoutChainKs, ite_true, rotToPort1, target, hk, List.getElem_cons_zero]
      omega

private theorem prefix_digit_le_stage_slack (F : Finset (ZMod n))
    {ms : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 ms)
    (mergeBound : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    {i : ℕ} (hi : i < ms.length) :
    fusionPrefixDigit ms i ≤ fusionStageSlack 0 ms i := by
  by_cases zero : i = 0
  · subst i
    simp [fusionPrefixDigit]
  · simpa only [fusionPrefixDigit, if_neg zero, List.getElem?_eq_getElem hi,
      List.get_eq_getElem] using
      merge_offset_le_stage_slack F chain mergeBound (by omega : 1 ≤ i) hi

/-- Each retained fusion digit uses only slack from its own stage. -/
theorem fusionPrefixCode_sum_le (F : Finset (ZMod n))
    {ms : List (IntervalMerge n)} (chain : LayoutChain F (singletonExecution n) 0 ms)
    (mergeBound : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    {L : ℕ} (hlen : L ≤ ms.length) :
    (fusionPrefixCode ms L).sum ≤ ∑ i ∈ range ms.length, fusionStageSlack 0 ms i := by
  rw [fusionPrefixCode, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range L, fusionStageSlack 0 ms i := by
      apply Finset.sum_le_sum
      intro i hi
      exact prefix_digit_le_stage_slack F chain mergeBound
        ((Finset.mem_range.mp hi).trans_le hlen)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hlen) (fun _ _ _ => Nat.zero_le _)

/-- Equal retained digits determine the full merge list. At an omitted
saturated stage the common prefix state has exactly one non-singleton packet. -/
theorem layoutChain_eq_of_prefix_codes_eq_of_saturated_suffix (hn : 3 ≤ n)
    (F : Finset (ZMod n)) {ms ts : List (IntervalMerge n)} {L : ℕ}
    (cm : LayoutChain F (singletonExecution n) 0 ms)
    (ct : LayoutChain F (singletonExecution n) 0 ts)
    (lengths : ms.length = ts.length) (hL : 0 < L)
    (firstM : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    (firstT : ∀ i (hi : i < ts.length), ts[i].kU + ts[i].kV ≤ i + 2)
    (satM : ∀ i (hi : i < ms.length), L ≤ i → ms[i].kU = i + 1)
    (satT : ∀ i (hi : i < ts.length), L ≤ i → ts[i].kU = i + 1)
    (codes : fusionPrefixCode ms L = fusionPrefixCode ts L) : ms = ts := by
  have prefixes : ∀ i ≤ ms.length, ms.take i = ts.take i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hm : i < ms.length := by omega
      have ht : i < ts.length := by omega
      have prefixEq := ih (by omega)
      have next : ms[i] = ts[i] := by
        apply merge_eq_of_take_eq_of_offset_eq F cm ct hm ht prefixEq
        by_cases kept : i < L
        · have digit := congrArg (fun c : List ℕ => getElem? c i) codes
          simp only [fusionPrefixCode, List.getElem?_ofFn, dif_pos kept, Option.some.injEq] at digit
          by_cases zero : i = 0
          · subst i
            simp only [fusionPrefixDigit, ite_true] at digit
            rw [first_stage_slack_eq ms hm (firstM 0 hm),
              first_stage_slack_eq ts ht (firstT 0 ht)] at digit
            have hmval := ZMod.val_lt (-ms[0].a)
            have htval := ZMod.val_lt (-ts[0].a)
            have same : ms[0].a = ts[0].a :=
              neg_injective (ZMod.val_injective (n := n) (by omega))
            simpa [List.take_zero, mergesFinalOrigin] using same
          · rw [fusionPrefixDigit, fusionPrefixDigit, if_neg zero, if_neg zero,
              List.getElem?_eq_getElem hm, List.getElem?_eq_getElem ht] at digit
            exact ZMod.val_injective (n := n) digit
        · exact layoutChain_saturated_offset_eq_of_take_eq hn F cm ct (by omega) hm ht prefixEq
            (satM i hm (by omega)) (satT i ht (by omega))
      rw [List.take_succ_eq_append_getElem hm, List.take_succ_eq_append_getElem ht,
        prefixEq, next]
  simpa [List.take_of_length_le, lengths] using prefixes ms.length le_rfl

/-! ## Combined encoding and shared witness -/

/-- The retained fusion-code length at a non-full rank. -/
def nearExtremalPrefixLength (j h : ℕ) : ℕ :=
  min j (max 1 (h - 1))

def canonicalDeficitCode (ms : List (IntervalMerge n)) (σ : FlowFinishSchedule n)
    (s L : ℕ) : List ℕ :=
  fusionPrefixCode ms L ++ σ.deficitCode s (n - s)

theorem canonicalDeficitCode_length (ms : List (IntervalMerge n))
    (σ : FlowFinishSchedule n) {s L : ℕ} (budget : FlowFinishBudget n s σ) :
    (canonicalDeficitCode ms σ s L).length = L + (2 * (s - 1) + 1) := by
  rw [canonicalDeficitCode, List.length_append, fusionPrefixCode_length,
    σ.deficitCode_length s (n - s) budget]

/-- A single chronological witness supplies the endpoint, the saturation
cut, and the combined deficit-code budget. -/
theorem near_extremal_canonical_encoding_witness (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (k s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n)
    (hrank : packetRank (run F (singletonExecution n) word).placed = s)
    (lower : ∀ representative, SameJointObject F representative word →
      R n - k ≤ representative.length) :
    let h := k + 1 - s * (s + 1) / 2
    let L := nearExtremalPrefixLength (n - s) h
    ∃ (ms : List (IntervalMerge n)) (schedule : FlowFinishSchedule n),
      LayoutChain F (singletonExecution n) 0 ms ∧
      ms.length = n - s ∧
      FlowFinishBudget n s schedule ∧
      (∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2) ∧
      SameJointObject F (layoutChainWord 0 ms ++ schedule.word) word ∧
      (∀ ride ∈ schedule.rides, ride.f ≤ n - s) ∧
      (∀ i (hi : i < ms.length), L ≤ i → ms[i].kU = i + 1) ∧
      (canonicalDeficitCode ms schedule s L).sum ≤ h := by
  dsimp only
  obtain ⟨ms, schedule, chain, hlen, budget, mergeBound, same, cap, htotal⟩ :=
    near_extremal_canonical_slack_witness hn F word k s hs hsn hrank lower
  let h := k + 1 - s * (s + 1) / 2
  let L := nearExtremalPrefixLength (n - s) h
  have cutLe : L ≤ ms.length := by rw [hlen]; exact Nat.min_le_left _ _
  have prefixSum := fusionPrefixCode_sum_le F chain mergeBound cutLe
  rw [hlen] at prefixSum
  refine ⟨ms, schedule, chain, hlen, budget, mergeBound, same, cap, ?_, ?_⟩
  · intro i hi cut
    have hcut : h < i + 2 := by
      change L ≤ i at cut
      dsimp [L, nearExtremalPrefixLength] at cut
      omega
    apply layoutChain_stage_saturated_of_slack_le hn F chain (by omega) mergeBound
      (h := h) ?_ i hi hcut
    rw [hlen]
    change _ ≤ h at htotal
    omega
  · change (canonicalDeficitCode ms schedule s L).sum ≤ h
    rw [canonicalDeficitCode, List.sum_append, schedule.deficitCode_sum s budget cap]
    exact (Nat.add_le_add_right prefixSum _).trans htotal

/-- Equality of the joint code suffices to recover the entire raw representative. -/
theorem canonical_word_eq_of_deficitCode_eq (hn : 3 ≤ n) (F : Finset (ZMod n))
    {ms ts : List (IntervalMerge n)} {σ τ : FlowFinishSchedule n} {s L : ℕ}
    (cm : LayoutChain F (singletonExecution n) 0 ms)
    (ct : LayoutChain F (singletonExecution n) 0 ts)
    (lengths : ms.length = ts.length) (hL : 0 < L)
    (sizeM : ∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2)
    (sizeT : ∀ i (hi : i < ts.length), ts[i].kU + ts[i].kV ≤ i + 2)
    (satM : ∀ i (hi : i < ms.length), L ≤ i → ms[i].kU = i + 1)
    (satT : ∀ i (hi : i < ts.length), L ≤ i → ts[i].kU = i + 1)
    (budσ : FlowFinishBudget n s σ) (budτ : FlowFinishBudget n s τ)
    (capσ : ∀ r ∈ σ.rides, r.f ≤ n - s) (capτ : ∀ r ∈ τ.rides, r.f ≤ n - s)
    (codes : canonicalDeficitCode ms σ s L = canonicalDeficitCode ts τ s L) :
    layoutChainWord 0 ms ++ σ.word = layoutChainWord 0 ts ++ τ.word := by
  have ⟨prefixEq, finishEq⟩ := List.append_inj
    (show fusionPrefixCode ms L ++ σ.deficitCode s (n - s) =
      fusionPrefixCode ts L ++ τ.deficitCode s (n - s) from codes)
    (by simp only [fusionPrefixCode_length])
  rw [layoutChain_eq_of_prefix_codes_eq_of_saturated_suffix hn F cm ct lengths hL
    sizeM sizeT satM satT prefixEq,
    FlowFinishSchedule.word_eq_of_deficitCode_eq budσ budτ capσ capτ finishEq]

end FusionLogEn
