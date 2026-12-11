import FusionLogEn.Forcing

/-! # Locate the actual fusions of a chronological log

The raw word decomposition identifies the state on both sides of each
specified fusion from its index in the complete log.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- A chronological prefix of the complete log can be separated by a raw-word
prefix that produces exactly that event prefix. -/
theorem completeFusionLog_prefix_split
    (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (word : List Letter) (H : List (FusionRecord (ZMod n)))
    (hlog : completeFusionLog F s word = H) (i : ℕ) (hi : i ≤ H.length) :
      ∃ pre post, word = pre ++ post ∧
        completeFusionLog F s pre = H.take i ∧
        completeFusionLog F (run F s pre) post = H.drop i := by
  induction i generalizing s word H with
  | zero =>
      exact ⟨[], word, rfl, rfl, hlog⟩
  | succ i ih =>
      have hpos : 0 < H.length := by omega
      obtain ⟨rho, records, hH⟩ := List.exists_cons_of_length_pos hpos
      rw [hH] at hlog hi ⊢
      clear hpos hH
      obtain ⟨first, rest, hw, hfree, h0, h1, hresult, htail⟩ :=
        completeFusionLog_first F s word rho records hlog
      have hrestBound : i ≤ records.length := by simpa using hi
      obtain ⟨pre, post, hwrest, hprelog, hpostlog⟩ :=
        ih (step F (run F s first) .d) rest records htail hrestBound
      refine ⟨first ++ [.d] ++ pre, post, ?_, ?_, ?_⟩
      · simp [hw, hwrest, List.append_assoc]
      · rw [List.append_assoc, completeFusionLog_append,
          (completeFusionLog_eq_nil_iff_fusionFree F s first).mpr hfree]
        simp only [List.nil_append, List.singleton_append, completeFusionLog, h0, h1,
          List.take_succ_cons, hprelog]
        congr
        cases rho
        simp_all
      · rw [List.append_assoc, run_append]
        exact hpostlog

/-- Locate the raw defect for a zero-based index of the complete log.
The prefixes immediately before and after the letter produce successive
log prefixes, and the two parents occupy their respective ports. -/
theorem completeFusionLog_indexed_split
    (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (word : List Letter) (H : List (FusionRecord (ZMod n)))
    (hlog : completeFusionLog F s word = H) (i : ℕ) (hi : i < H.length) :
    ∃ pre post, word = pre ++ .d :: post ∧
      completeFusionLog F s pre = H.take i ∧
      completeFusionLog F s (pre ++ [.d]) = H.take (i + 1) ∧
      (run F s pre).placed 0 = some H[i].left ∧
      (run F s pre).placed 1 = some H[i].right ∧
      (run F s (pre ++ [.d])).placed 0 = some H[i].result ∧
      H[i].result = H[i].left ∪ H[i].right ∧
      completeFusionLog F (run F s (pre ++ [.d])) post = H.drop (i + 1) := by
  obtain ⟨initial, tail, hw, hpre, htail⟩ :=
    completeFusionLog_prefix_split F s word H hlog i hi.le
  rw [List.drop_eq_getElem_cons hi] at htail
  obtain ⟨inter, post, htailWord, hfree, hleft, hright, hresult, hpost⟩ :=
    completeFusionLog_first F (run F s initial) tail H[i] _ htail
  let pre := initial ++ inter
  have hword : word = pre ++ .d :: post := by
    rw [hw, htailWord, List.append_assoc]
  have hpreLog : completeFusionLog F s pre = H.take i := by
    rw [show pre = initial ++ inter from rfl, completeFusionLog_append, hpre,
      (completeFusionLog_eq_nil_iff_fusionFree F _ _).mpr hfree, List.append_nil]
  have hbefore : run F s pre = run F (run F s initial) inter :=
    run_append F s initial inter
  have hleft' : (run F s pre).placed 0 = some H[i].left := by rwa [hbefore]
  have hright' : (run F s pre).placed 1 = some H[i].right := by rwa [hbefore]
  have hsingle : completeFusionLog F (run F s pre) [.d] = [H[i]] := by
    simp only [completeFusionLog, hleft', hright']
    rw [← hresult]
  refine ⟨pre, post, hword, hpreLog, ?_, hleft', hright', ?_, hresult, ?_⟩
  · rw [completeFusionLog_append, hpreLog, hsingle, List.take_succ_eq_append_getElem hi]
  · rw [run_append]
    change (stepDefect F (run F s pre)).placed 0 = _
    rw [stepDefect_placed]
    simp [fusionPlacement, hleft', hright', hresult]
  · rw [run_append, hbefore]
    exact hpost

omit [NeZero n] in
theorem farLog_length (hn : 3 ≤ n) : (farLog n).length = n - 1 := by
  simp [farLog, allRLog, allRPostLog_length]
  omega

omit [NeZero n] in
private theorem mem_left_of_mem_farLog (rho : FusionRecord (ZMod n))
    (hmem : rho ∈ farLog n) : (1 : ZMod n) ∈ rho.left := by
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.mp hmem
  have hzero := allRLog_left_mem n record hrecord
  change (1 : ZMod n) ∈ record.left.map (shift n)
  exact Finset.mem_map.mpr ⟨0, hzero, by simp [shift]⟩

omit [NeZero n] in
private theorem rightFusionLog_right_getElem (carrier : Finset (ZMod n))
    (partners : List (ZMod n)) (i : ℕ) (hi : i < partners.length) :
    ((rightFusionLog carrier partners)[i]'(by simpa [rightFusionLog_length] using hi)).right =
      {partners[i]} := by
  induction partners generalizing carrier i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero => rfl
      | succ i =>
          exact ih (carrier ∪ {a}) i (by simpa using hi)

omit [NeZero n] in
/-- Every record of the far log pulls the next source singleton. The last
record uses the integer representative `n` for atom zero. -/
theorem farLog_getElem_right (i : ℕ) (hi : i < (farLog n).length) :
    (farLog n)[i].right = {((i + 2 : ℕ) : ZMod n)} := by
  cases i with
  | zero => simp [farLog, allRLog, allRRegistration, mapRec, shift, one_add_one_eq_two]
  | succ k =>
      have hpost : k < (allRPostLog n).length := by
        simpa [farLog, allRLog] using hi
      have hpartners : k < (allRPartners n).length := by
        simpa [allRPostLog, rightFusionLog_length] using hpost
      have hright := rightFusionLog_right_getElem (allRSelectedPair n) (allRPartners n) k
        hpartners
      have hpostRight : (allRPostLog n)[k].right = {((k + 2 : ℕ) : ZMod n)} := by
        rw [show (allRPostLog n)[k].right = {(allRPartners n)[k]} from hright]
        simp [allRPartners]
      simp [farLog, allRLog, mapRec, hpostRight, shift, Nat.cast_add]
      ring

/-- Locate any fusion of a realised far-log prefix. Its right parent is the
specified singleton, its left parent contains atom one, and its result is
at port zero immediately after the indexed defect. -/
theorem farLog_take_indexed_fusion (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (j i : ℕ)
    (hj : j < n) (hi : i < j)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j) :
    ∃ pre post, word = pre ++ .d :: post ∧
      completeFusionLog F (singletonExecution n) pre = (farLog n).take i ∧
      completeFusionLog F (singletonExecution n) (pre ++ [.d]) =
        (farLog n).take (i + 1) ∧
      (1 : ZMod n) ∈ ((run F (singletonExecution n) pre).placed 0).getD ∅ ∧
      (run F (singletonExecution n) pre).placed 1 =
        some {((i + 2 : ℕ) : ZMod n)} ∧
      (1 : ZMod n) ∈ ((run F (singletonExecution n) (pre ++ [.d])).placed 0).getD ∅ := by
  let H := (farLog n).take j
  have hlen : H.length = j := by simp [H, farLog_length hn, Nat.min_eq_left (show j ≤ n - 1 by omega)]
  have hiH : i < H.length := by simpa [hlen] using hi
  have hiFar : i < (farLog n).length := by
    rw [farLog_length hn]
    omega
  have hH : H[i] = (farLog n)[i] := List.getElem_take
  have hleft := mem_left_of_mem_farLog (farLog n)[i] (List.getElem_mem hiFar)
  have hright := farLog_getElem_right i hiFar
  obtain ⟨pre, post, hword, hpre, hpost, h0, h1, hresult, hresultEq, _⟩ :=
    completeFusionLog_indexed_split F (singletonExecution n) word H hlog i hiH
  rw [hH] at h0 h1 hresult hresultEq
  refine ⟨pre, post, hword, ?_, ?_, ?_, h1.trans (congrArg some hright), ?_⟩
  · rw [hpre]
    simp [H, List.take_take, Nat.min_eq_left hi.le]
  · rw [hpost]
    simp [H, List.take_take, Nat.min_eq_left (show i + 1 ≤ j by omega)]
  · simpa only [h0, Option.getD_some] using hleft
  · rw [hresult, Option.getD_some, hresultEq]
    exact Finset.mem_union_left _ hleft

/-- F0 and F1 charge the first fusion and each subsequent continuation of
the far log. This bound applies to the actual prefix ending at any of its
successive fusions. -/
theorem farLog_take_p_count_lower_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (j : ℕ)
    (hj : 1 ≤ j) (hjn : j < n)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j) :
    (n - 1) + n * (j - 1) ≤ word.count .p := by
  let first := mapRec (shift n) (allRRegistration n)
  let records := ((allRPostLog n).map (mapRec (shift n))).take (j - 1)
  have hfar : farLog n = first :: (allRPostLog n).map (mapRec (shift n)) := rfl
  have hlog' : completeFusionLog F (singletonExecution n) word = first :: records := by
    rw [hlog, hfar]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp [records, Nat.add_comm]
  obtain ⟨pre, post, hword, hfree, hleft, hright, _, hpost⟩ :=
    completeFusionLog_first F (singletonExecution n) word first records hlog'
  have hrot := fusionFree_full_only_rotations F (singletonExecution n)
    pre (by intro q; simp [singletonExecution]) hfree
  have hprePort := run_replicate_placed F pre.length 0
  rw [← pWord_eq_replicate, ← hrot, hleft] at hprePort
  have hfirstLeft : first.left = {1} := by simp [first, mapRec, allRRegistration, shift]
  have hmark : (1 : ZMod n) ∈ first.left := by simp [hfirstLeft]
  have hsingleton : ({1} : Finset (ZMod n)) = {0 - (pre.length : ZMod n)} := by
    simpa [hfirstLeft] using Option.some.inj hprePort
  have hpreCast : (pre.length : ZMod n) = -1 := by
    have hpoint : (1 : ZMod n) = -(pre.length : ZMod n) := by
      simpa only [zero_sub] using Finset.singleton_injective hsingleton
    simpa only [neg_neg] using (congrArg Neg.neg hpoint).symm
  have hpreBudget : n - 1 ≤ pre.count .p := by
    have hlen : n - 1 ≤ pre.length := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      have hval := congrArg ZMod.val hpreCast
      rw [ZMod.val_natCast, ZMod.val_neg_one] at hval
      exact hval.symm ▸ Nat.mod_le pre.length (m + 1)
    rw [hrot, pWord_eq_replicate]
    simpa using hlen
  let after := step F (run F (singletonExecution n) pre) .d
  have hmarked : (1 : ZMod n) ∈ (after.placed 0).getD ∅ := by
    change (1 : ZMod n) ∈ ((stepDefect F (run F (singletonExecution n) pre)).placed 0).getD ∅
    rw [stepDefect_placed]
    simpa [fusionPlacement, hleft, hright] using Finset.mem_union_left first.right hmark
  have everyLeft : ∀ rho ∈ records, (1 : ZMod n) ∈ rho.left := by
    intro rho member
    exact mem_left_of_mem_farLog rho (by
      rw [hfar]
      exact List.mem_cons.mpr (Or.inr (List.mem_of_mem_take member)))
  obtain ⟨inter, tail, _, hsplit, intervals, _, _⟩ :=
    rightFusionIntervals_of_completeFusionLog F 1 (by omega) records after post hmarked
      (defect_port_one_empty F _ (by omega)) hpost everyLeft
  have hordered : SourceOrdered after.placed :=
    step_ordered F _ .d (by omega)
      (run_ordered F _ pre (by omega) singletonExecution_ordered)
  have hlength : records.length = j - 1 := by
    simp [records, allRPostLog_length, Nat.min_eq_left (show j - 1 ≤ n - 2 by omega)]
  have hinter := intervals.rotation_lower_bound (by omega) hordered
  rw [hlength, Nat.mul_comm (j - 1) n] at hinter
  rw [hword, hsplit]
  simp only [List.count_append, List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  omega

/-- Locate the last fusion of a nonempty realised far-log prefix and charge
all rotations forced through that letter. -/
theorem farLog_take_last_fusion_p_count_lower_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) (j : ℕ)
    (hj : 1 ≤ j) (hjn : j < n)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j) :
    ∃ pre post, word = pre ++ .d :: post ∧
      completeFusionLog F (singletonExecution n) (pre ++ [.d]) = (farLog n).take j ∧
      (1 : ZMod n) ∈ ((run F (singletonExecution n) (pre ++ [.d])).placed 0).getD ∅ ∧
      (n - 1) + n * (j - 1) ≤ (pre ++ [.d]).count .p := by
  obtain ⟨pre, post, hword, _, hprefix, _, _, hmarked⟩ :=
    farLog_take_indexed_fusion hn F word j (j - 1) hjn (by omega) hlog
  rw [Nat.sub_add_cancel hj] at hprefix
  exact ⟨pre, post, hword, hprefix, hmarked,
    farLog_take_p_count_lower_bound hn F (pre ++ [.d]) j hj hjn hprefix⟩

end FusionLogEn
