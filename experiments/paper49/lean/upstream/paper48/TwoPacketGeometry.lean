import IsolationProbe

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogCompression

variable {n : ℕ} [NeZero n]

def pointStep (letter : Letter) (p : ZMod n) : ZMod n :=
  wordMap [letter] p

omit [NeZero n] in
@[simp] theorem pointStep_p (a : ZMod n) : pointStep .p a = a + 1 := rfl
omit [NeZero n] in
@[simp] theorem pointStep_d (a : ZMod n) : pointStep .d a = collapsePosition a := rfl

omit [NeZero n] in
theorem wordMap_cons (l : Letter) (w : Word) (a : ZMod n) :
    wordMap (l :: w) a = wordMap w (pointStep l a) := by
  change wordMap ([l] ++ w) a = _
  rw [wordMap_append]
  rfl

def gap (a b : ZMod n) : ℕ := (a - b).val

def toPort (a : ZMod n) : ℕ := (1 - a).val

/-- The directed candidate moves the first packet into the second. -/
def directedCost (a b : ZMod n) : ℕ := toPort a + 2 * gap a b - 1

def firstFusionCost (a b : ZMod n) : ℕ := min (directedCost a b) (directedCost b a)

def directedStem (a b : ZMod n) : Word :=
  pWord (toPort a) ++ dpWord (gap a b - 1)

def directedWord (a b : ZMod n) : Word := directedStem a b ++ [Letter.d]

omit [NeZero n] in
theorem zero_ne_one_of_ring_size (hn : 2 ≤ n) : (0 : ZMod n) ≠ 1 := by
  intro h
  have := ZMod.one_eq_zero_iff.mp h.symm
  omega

theorem gap_pos {a b : ZMod n} (h : a ≠ b) : 0 < gap a b := by
  apply Nat.pos_of_ne_zero
  intro h0
  apply h
  apply sub_eq_zero.mp
  rw [← ZMod.natCast_zmod_val (a - b), show (a - b).val = 0 from h0, Nat.cast_zero]

omit [NeZero n] in
private theorem val_one_of_ring_size (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]

private theorem val_sub_one_of_ne_zero (t : ZMod n) (hn : 2 ≤ n) (ht : t ≠ 0) :
    (t - 1).val = t.val - 1 := by
  have hpos : 0 < t.val := by
    apply Nat.pos_of_ne_zero
    intro he
    apply ht
    rw [← ZMod.natCast_zmod_val t, he, Nat.cast_zero]
  rw [ZMod.val_sub (by rw [val_one_of_ring_size hn]; omega), val_one_of_ring_size hn]

private theorem val_sub_one_ge (t : ZMod n) (hn : 2 ≤ n) :
    t.val ≤ (t - 1).val + 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [val_sub_one_of_ne_zero t hn ht]
    omega

omit [NeZero n] in
theorem directedCost_at_ports (hn : 2 ≤ n) :
    directedCost (1 : ZMod n) 0 = 1 := by
  simp [directedCost, toPort, gap, val_one_of_ring_size hn]

/-- No nonfusing letter can reduce the directed cost potential by two. -/
theorem directedCost_le_step (hn : 2 ≤ n) (l : Letter) (a b : ZMod n)
    (h : pointStep l a ≠ pointStep l b) :
    directedCost a b ≤ directedCost (pointStep l a) (pointStep l b) + 1 := by
  cases l with
  | p =>
      simp only [pointStep_p, directedCost, toPort, gap, add_sub_add_right_eq_sub]
      have hr := val_sub_one_ge (1 - a) hn
      have eq : (1 : ZMod n) - (a + 1) = (1 - a) - 1 := by abel
      rw [eq]
      omega
  | d =>
      simp only [pointStep_d, collapsePosition] at h ⊢
      by_cases ha : a = 1 <;> by_cases hb : b = 1
      · simp only [ha, hb, if_true, ne_self_iff_false] at h
      · simp only [ha, hb, if_true, if_false] at h ⊢
        have hgap : (1 - b).val ≤ (0 - b).val + 1 := by
          have h' := val_sub_one_ge (1 - b) hn
          have eq : (1 : ZMod n) - b - 1 = 0 - b := by abel
          simpa only [eq] using h'
        simp only [directedCost, toPort, gap, sub_self, ZMod.val_zero, sub_zero,
          val_one_of_ring_size hn]
        omega
      · simp only [ha, hb, if_true, if_false] at h ⊢
        have hgap : (a - 1).val ≤ a.val := by
          rw [val_sub_one_of_ne_zero a hn h]
          omega
        simp only [directedCost, toPort, gap, sub_zero]
        omega
      · simp only [ha, hb, if_false]
        omega

theorem directedCost_le_length_to_ports (hn : 2 ≤ n) (a b : ZMod n) (word : Word)
    (ha : wordMap word a = 1) (hb : wordMap word b = 0) :
    directedCost a b ≤ word.length + 1 := by
  induction word generalizing a b with
  | nil =>
      change a = 1 at ha
      change b = 0 at hb
      simp [ha, hb, directedCost_at_ports hn]
  | cons l w ih =>
      rw [wordMap_cons] at ha hb
      have hd : pointStep l a ≠ pointStep l b :=
        fun h => (zero_ne_one_of_ring_size (n := n) hn) (hb.symm.trans
          ((congrArg (wordMap w) h).symm.trans ha))
      have hnext := ih _ _ ha hb
      have hcost := directedCost_le_step hn l a b hd
      simp only [List.length_cons]
      omega

theorem directedStem_at_ports (a b : ZMod n) (hne : a ≠ b) :
    wordMap (directedStem a b) a = 1 ∧ wordMap (directedStem a b) b = 0 := by
  have hk : 0 < gap a b := gap_pos hne
  have hkn : gap a b < n := ZMod.val_lt _
  have hzero : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have rot : (toPort a : ZMod n) = 1 - a := ZMod.natCast_zmod_val _
  have castGap : (gap a b : ZMod n) = a - b := ZMod.natCast_zmod_val _
  constructor
  · rw [directedStem, wordMap_append, Function.comp_apply, rotationWordMap, rot,
      show a + (1 - a) = 1 by abel]
    simpa using dpWordMap_distance (n := n) 0 (gap a b - 1) hzero
  · rw [directedStem, wordMap_append, Function.comp_apply, rotationWordMap, rot,
      show b + (1 - a) = 1 - (gap a b : ZMod n) by rw [castGap]; abel,
      dpWordMap_distance _ _ hkn, show gap a b - (gap a b - 1) = 1 by omega]
    simp

theorem directedWord_length (a b : ZMod n) (hne : a ≠ b) :
    (directedWord a b).length = directedCost a b := by
  have hk := gap_pos hne
  simp [directedWord, directedStem, directedCost, pWord_length, dpWord_length]
  omega

end HistoryContextAlgebra
