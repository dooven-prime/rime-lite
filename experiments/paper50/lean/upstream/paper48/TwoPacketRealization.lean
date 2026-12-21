import PairRestriction

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogReplay

variable {n : ℕ} [NeZero n]

theorem localLetters_wordMap (q a : ZMod n) :
    wordMap (localLetters q) a = if a = q + 1 then q else a := by
  simp only [localLetters, List.append_assoc, wordMap_append, Function.comp_apply,
    rotationWordMap, ZMod.natCast_zmod_val]
  change collapsePosition (a + -q) + q = _
  by_cases ha : a = q + 1
  · simp [ha, collapsePosition]
  · have he : a + -q ≠ 1 := by
      intro he
      apply ha
      linear_combination he
    rw [if_neg ha, collapsePosition, if_neg he]
    abel

def slideWord (a : ZMod n) : ℕ → Word
  | 0 => []
  | k + 1 => localLetters (a - 1) ++ slideWord (a - 1) k

private theorem gap_slide (a b : ZMod n) (hn : 2 ≤ n) (hne : a ≠ b) :
    gap (a - 1) b = gap a b - 1 := by
  have he : a - 1 - b = (a - b) - 1 := by abel
  have hv : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hg := gap_pos hne
  unfold gap at hg ⊢
  rw [he, ZMod.val_sub (by rw [hv]; omega), hv]

theorem slideWord_at_pair (a b : ZMod n) (k : ℕ) (hn : 2 ≤ n)
    (hk : k < gap a b) : wordMap (slideWord a k) a = a - (k : ZMod n) ∧
      wordMap (slideWord a k) b = b := by
  induction k generalizing a with
  | zero => simp [slideWord, wordMap, forwardMapRun]
  | succ k ih =>
      have hne : a ≠ b := by
        intro h
        subst a
        simp [gap] at hk
      have hgap := gap_slide a b hn hne
      have htail : k < gap (a - 1) b := by omega
      obtain ⟨h₁, h₂⟩ := ih (a - 1) htail
      have hm : wordMap (localLetters (a - 1)) a = a - 1 := by
        rw [localLetters_wordMap, sub_add_cancel, if_pos rfl]
      have hstay : wordMap (localLetters (a - 1)) b = b := by
        rw [localLetters_wordMap, sub_add_cancel, if_neg hne.symm]
      constructor
      · rw [slideWord, wordMap_append, Function.comp_apply, hm, h₁]
        push_cast
        abel
      · rw [slideWord, wordMap_append, Function.comp_apply, hstay, h₂]

omit [NeZero n] in
private theorem gap_zero_one (hn : 2 ≤ n) : gap (0 : ZMod n) 1 = n - 1 := by
  have hc : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [gap, zero_sub, ← hc, ZMod.val_natCast_of_lt (by omega : n - 1 < n)]

theorem twoPoint_route (a b : ZMod n) (hne : a ≠ b) (hn : 2 ≤ n) :
    ∃ tail : Word, wordMap tail (0 : ZMod n) = a ∧ wordMap tail 1 = b := by
  let t := a - (b - 1)
  let k := (-t).val
  have ht : t ≠ 1 := by
    intro h
    apply hne
    change a - (b - 1) = 1 at h
    linear_combination h
  have hc : (k : ZMod n) = -t := ZMod.natCast_zmod_val _
  have hklt : k < n := ZMod.val_lt _
  have hk : k < gap (0 : ZMod n) 1 := by
    rw [gap_zero_one hn]
    have hne' : k ≠ n - 1 := by
      intro he
      have hcast : ((n - 1 : ℕ) : ZMod n) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [he, hcast] at hc
      exact ht (neg_injective hc.symm)
    omega
  let shift := (b - 1).val
  have hshift : (shift : ZMod n) = b - 1 := ZMod.natCast_zmod_val _
  obtain ⟨h₀, h₁⟩ := slideWord_at_pair (0 : ZMod n) 1 k hn hk
  refine ⟨slideWord (0 : ZMod n) k ++ pWord shift, ?_, ?_⟩
  · rw [wordMap_append, Function.comp_apply, h₀, rotationWordMap, hc, hshift, zero_sub, neg_neg]
    dsimp [t]
    abel
  · rw [wordMap_append, Function.comp_apply, h₁, rotationWordMap, hshift]
    abel

def twoPlacedMap (a b : ZMod n) (z : ZMod n) : ZMod n :=
  if z = 0 then a else b

omit [NeZero n] in
theorem twoPlacedMap_covers (a b : ZMod n) (hn : 2 ≤ n) :
    PairCovers (twoPlacedMap a b) 0 1 := by
  have h10 := (zero_ne_one_of_ring_size (n := n) hn).symm
  intro z
  by_cases hz : z = 0 <;> simp [twoPlacedMap, hz, h10]

/-- A single actual rank-two history admits every placement of its two
packets, retaining its complete log when the two output sites differ. -/
theorem reachable_twoPlacedMap (F : Finset (ZMod n)) (a b : ZMod n)
    (hne : a ≠ b) (hn : 3 ≤ n) :
    ∃ w : Word, (summarize F w).position = twoPlacedMap a b ∧
      (summarize F w).history = (summarize F (isolateWord (0 : ZMod n))).history := by
  let u := isolateWord (0 : ZMod n)
  have hu : (summarize F u).position = twoPlacedMap 0 1 := by
    funext z
    exact isolateWordMap 0 z hn
  obtain ⟨tail, h₀, h₁⟩ := twoPoint_route a b hne (by omega)
  have h10 := (zero_ne_one_of_ring_size (n := n) (by omega)).symm
  have hpre : pairLog (twoPlacedMap (0 : ZMod n) 1 0) (twoPlacedMap 0 1 1) tail = [] := by
    have he : wordMap tail (0 : ZMod n) ≠ wordMap tail 1 := by rw [h₀, h₁]; exact hne
    simpa [twoPlacedMap, h10] using
      pairLog_nil_of_distinct_endpoint 0 1 tail he
  have hp : (run F (singletonExecution n) u).placed = placementOfMap (twoPlacedMap 0 1) :=
    (summarize_placed F u (by omega)).trans (congrArg placementOfMap hu)
  have hf := actualTrace_nil_of_covered_pairLog_nil F _ _ hp 0 1
    (twoPlacedMap_covers _ _ (by omega)) tail (by omega) hpre
  refine ⟨u ++ tail, ?_, ?_⟩
  · funext z
    change wordMap (u ++ tail) z = _
    rw [wordMap_append, Function.comp_apply, show wordMap u = twoPlacedMap 0 1 from hu]
    by_cases hz : z = 0 <;> simp only [twoPlacedMap, hz, if_true, if_false, h₀, h₁]
  · change eventTrace F (singletonExecution n) (u ++ tail) = eventTrace F (singletonExecution n) u
    rw [eventTrace_append, hf, List.append_nil]

theorem short_actual_suffix_nil (F : Finset (ZMod n)) (x : Word) (a b : ZMod n)
    (hn : 2 ≤ n) (hm : (summarize F x).position = twoPlacedMap a b)
    (v : Word) (hv : v.length < firstFusionCost a b) :
    (summarize F (x ++ v)).history = (summarize F x).history := by
  have h10 := (zero_ne_one_of_ring_size (n := n) hn).symm
  have hpair : pairLog a b v = [] := by
    by_contra h
    have := firstFusionCost_le_of_pairLog_ne_nil a b v hn h
    omega
  have hp := (summarize_placed F x hn).trans (congrArg placementOfMap hm)
  have ht := actualTrace_nil_of_covered_pairLog_nil F _ _ hp 0 1
    (twoPlacedMap_covers _ _ hn) v hn
    (by simpa [twoPlacedMap, h10] using hpair)
  change eventTrace F (singletonExecution n) (x ++ v) = eventTrace F (singletonExecution n) x
  rw [eventTrace_append, ht, List.append_nil]

end HistoryContextAlgebra
