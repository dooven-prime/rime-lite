import TwoPacketTrace

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

theorem toPort_injective : Function.Injective (toPort : ZMod n → ℕ) := by
  intro a b h
  have hc := congrArg (fun r : ℕ => (r : ZMod n)) h
  change (((1 - a).val : ℕ) : ZMod n) = (((1 - b).val : ℕ) : ZMod n) at hc
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
  exact sub_right_inj.mp hc

theorem toPort_dpWord (a : ZMod n) (k : ℕ) :
    toPort (wordMap (dpWord k) a) = toPort a - k := by
  have ha : a = 1 - (toPort a : ZMod n) := by
    unfold toPort
    rw [ZMod.natCast_zmod_val]
    ring
  have he : wordMap (dpWord k) a = 1 - ((toPort a - k : ℕ) : ZMod n) := by
    conv_lhs => rw [ha]
    exact dpWordMap_distance _ _ (ZMod.val_lt (1 - a))
  rw [toPort, he, sub_sub_cancel, ZMod.val_natCast_of_lt]
  exact lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (1 - a))

private theorem toPort_rotated_second (a b : ZMod n) :
    toPort (b + (toPort a : ZMod n)) = gap a b := by
  unfold toPort gap
  rw [ZMod.natCast_zmod_val]
  congr 1
  abel

omit [NeZero n] in
theorem firstFusionCost_comm (a b : ZMod n) :
    firstFusionCost a b = firstFusionCost b a := Nat.min_comm _ _

/-- At the minimal first-hit budget the directed witness determines the
two literal starting positions among configurations with no earlier hit. -/
theorem directedWord_rigid (a b c d : ZMod n) (hab : a ≠ b) (hn : 2 ≤ n)
    (hcost : (directedWord a b).length ≤ firstFusionCost c d)
    (hlog : pairLog c d (directedWord a b) = [true]) : a = c ∧ b = d := by
  let r := toPort a
  let k := gap a b
  have hk : 0 < k := gap_pos hab
  have hprefix : (directedStem a b).length < firstFusionCost c d := by
    have ht : (directedStem a b).length + 1 = (directedWord a b).length := by
      simp [directedWord]
    omega
  have hempty : pairLog c d (directedStem a b) = [] := by
    by_contra h
    have := firstFusionCost_le_of_pairLog_ne_nil c d _ hn h
    omega
  rw [directedWord, pairLog_append, hempty, List.nil_append] at hlog
  have he : pairEvent (wordMap (directedStem a b) c) (wordMap (directedStem a b) d) .d =
      some true := by
    generalize h : pairEvent (wordMap (directedStem a b) c)
      (wordMap (directedStem a b) d) .d = e
    change (pairEvent (wordMap (directedStem a b) c)
      (wordMap (directedStem a b) d) .d).toList ++ [] = [true] at hlog
    rw [h] at hlog
    cases e with
    | none => simp at hlog
    | some v =>
        simp at hlog
        subst v
        rfl
  obtain ⟨_, hc, hd⟩ := (pairEvent_true_iff _ _ _).mp he
  simp only [directedStem, wordMap_append, Function.comp_apply, rotationWordMap] at hc hd
  change wordMap (dpWord (k - 1)) (c + (r : ZMod n)) = 1 at hc
  change wordMap (dpWord (k - 1)) (d + (r : ZMod n)) = 0 at hd
  let h := toPort (c + (r : ZMod n))
  have hbound : h ≤ k - 1 := by
    have ht := toPort_dpWord (c + (r : ZMod n)) (k - 1)
    rw [hc] at ht
    have h0 : toPort (1 : ZMod n) = 0 := by simp [toPort]
    rw [h0] at ht
    change 0 = h - (k - 1) at ht
    omega
  have hdb : d = b := by
    have ht := toPort_dpWord (d + (r : ZMod n)) (k - 1)
    rw [hd] at ht
    have h1 : toPort (0 : ZMod n) = 1 := by
      simp [toPort, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [h1] at ht
    have ht' : toPort (d + (r : ZMod n)) = k := by omega
    have heq : toPort (d + (r : ZMod n)) = toPort (b + (r : ZMod n)) :=
      ht'.trans (toPort_rotated_second a b).symm
    exact add_right_cancel (toPort_injective heq)
  have hcast : (r : ZMod n) = 1 - a := ZMod.natCast_zmod_val _
  have hcpos : c = a - (h : ZMod n) := by
    have hh : (h : ZMod n) = 1 - (c + (r : ZMod n)) := ZMod.natCast_zmod_val _
    rw [hcast] at hh
    linear_combination hh
  have hnzero : h = 0 := by
    by_contra! hne
    have hrc : toPort c ≤ r + h := by
      have hval : (1 : ZMod n) - c = ((r + h : ℕ) : ZMod n) := by
        rw [hcpos, Nat.cast_add, hcast]
        abel
      unfold toPort
      rw [hval, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have hgap : gap c d = k - h := by
      have hcastGap : (k : ZMod n) = a - b := ZMod.natCast_zmod_val _
      have heq : c - d = ((k - h : ℕ) : ZMod n) := by
        rw [hcpos, hdb, Nat.cast_sub (by omega : h ≤ k), hcastGap]
        abel
      unfold gap
      rw [heq, ZMod.val_natCast_of_lt]
      have hkn : k < n := ZMod.val_lt (a - b)
      omega
    have hlen := directedWord_length a b hab
    have hdir := Nat.min_le_left (directedCost c d) (directedCost d c)
    have he : directedCost a b ≤ directedCost c d := hlen ▸ hcost.trans hdir
    change r + 2 * k - 1 ≤ toPort c + 2 * gap c d - 1 at he
    rw [hgap] at he
    omega
  exact ⟨by simpa [hnzero] using hcpos.symm, hdb.symm⟩

theorem pair_separator_of_smaller_cost (a b c d : ZMod n) (hab : a ≠ b)
    (hdiff : (a, b) ≠ (c, d)) (hn : 2 ≤ n) (hcost : firstFusionCost a b ≤ firstFusionCost c d) :
    ∃ w : Word, w.length = firstFusionCost a b ∧ pairLog a b w ≠ pairLog c d w := by
  by_cases h : directedCost a b ≤ directedCost b a
  · have hlen : (directedWord a b).length = firstFusionCost a b := by
      rw [directedWord_length _ _ hab, firstFusionCost, min_eq_left h]
    refine ⟨directedWord a b, hlen, ?_⟩
    intro he
    have hkeys := directedWord_rigid a b c d hab hn (hlen.symm ▸ hcost)
      (he.symm.trans (pairLog_directedWord a b hab hn))
    exact hdiff (Prod.ext hkeys.1 hkeys.2)
  · have hlen : (directedWord b a).length = firstFusionCost a b := by
      rw [directedWord_length _ _ hab.symm, firstFusionCost, min_eq_right (by omega)]
    refine ⟨directedWord b a, hlen, ?_⟩
    intro he
    have hswap : pairLog b a (directedWord b a) = pairLog d c (directedWord b a) := by
      rw [pairLog_swap a b _ hn, pairLog_swap c d _ hn, he]
    have hlim : (directedWord b a).length ≤ firstFusionCost d c := by
      rw [hlen, firstFusionCost_comm d c]
      exact hcost
    have hkeys := directedWord_rigid b a d c hab.symm hn hlim
      (hswap.symm.trans (pairLog_directedWord b a hab.symm hn))
    exact hdiff (Prod.ext hkeys.2 hkeys.1)

theorem two_packet_exact_separation (a b c d : ZMod n) (hab : a ≠ b) (hcd : c ≠ d)
    (hdiff : (a, b) ≠ (c, d)) (hn : 2 ≤ n) :
    (∃ w : Word, w.length = min (firstFusionCost a b) (firstFusionCost c d) ∧
        pairLog a b w ≠ pairLog c d w) ∧
      (∀ w : Word, w.length < min (firstFusionCost a b) (firstFusionCost c d) →
        pairLog a b w = pairLog c d w) := by
  constructor
  · by_cases h : firstFusionCost a b ≤ firstFusionCost c d
    · simpa only [min_eq_left h] using pair_separator_of_smaller_cost a b c d hab hdiff hn h
    · have h' : firstFusionCost c d ≤ firstFusionCost a b := by omega
      obtain ⟨w, hw, hsep⟩ := pair_separator_of_smaller_cost c d a b hcd hdiff.symm hn h'
      exact ⟨w, hw.trans (min_eq_right h').symm, hsep.symm⟩
  · intro w hw
    have ha : w.length < firstFusionCost a b := lt_of_lt_of_le hw (Nat.min_le_left _ _)
    have hb : w.length < firstFusionCost c d := lt_of_lt_of_le hw (Nat.min_le_right _ _)
    rw [(firstFusionCost_exact a b hab hn).2 w ha, (firstFusionCost_exact c d hcd hn).2 w hb]

end HistoryContextAlgebra
