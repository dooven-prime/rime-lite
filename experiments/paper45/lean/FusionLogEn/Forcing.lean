import FusionLogEn.Far

/-! # Forcing constraint F0 (first-fusion offset), for arbitrary logs

notes/radius-upper-bound.md §4, F0: from the singleton start (rank `n`), every letter
before the first fusion is a `p`. If the first record is `({a}, {a+1})`, the number
`m` of leading rotations satisfies `m ≡ -a (mod n)`, so `m ≥ (-a).val`.
This holds for every word and every log, not only for the far object.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- The first fusion record of any word from the singleton start is `({-m}, {1-m})`,
where `m` is the number of leading `p` letters. -/
theorem first_fusion_shape (F : Finset (ZMod n)) {w : List Letter}
    {r : FusionRecord (ZMod n)} {rest : List (FusionRecord (ZMod n))}
    (h : completeFusionLog F (singletonExecution n) w = r :: rest) :
    ∃ m u, w = List.replicate m .p ++ (.d :: u) ∧
      r.left = {-(m : ZMod n)} ∧ r.right = {1 - (m : ZMod n)} := by
  obtain ⟨m, tl, hw, htl⟩ := leading_p_decomp w
  rw [hw, completeFusionLog_append, completeFusionLog_pWord, List.nil_append] at h
  rcases htl with rfl | ⟨u, rfl⟩
  · simp [completeFusionLog] at h
  · refine ⟨m, u, hw, ?_⟩
    have h0 := run_replicate_placed F m 0
    have h1 := run_replicate_placed F m 1
    simp only [completeFusionLog] at h
    rw [h0, h1] at h
    simp only [List.cons.injEq] at h
    obtain ⟨hr, -⟩ := h
    subst hr
    simp

/-- F0: if the first record has left parent `{a}`, the word starts with at least
`(-a).val` rotations followed by a `d`; in particular `(-a).val + 1 ≤ w.length`. -/
theorem first_fusion_offset (F : Finset (ZMod n)) {w : List Letter} {a : ZMod n}
    {r : FusionRecord (ZMod n)} {rest : List (FusionRecord (ZMod n))}
    (h : completeFusionLog F (singletonExecution n) w = r :: rest) (ha : r.left = {a}) :
    ∃ m u, w = List.replicate m .p ++ (.d :: u) ∧ (m : ZMod n) = -a ∧ (-a).val ≤ m := by
  obtain ⟨m, u, hw, hl, -⟩ := first_fusion_shape F h
  rw [ha, Finset.singleton_inj] at hl
  have hm : (m : ZMod n) = -a := by rw [hl]; ring
  refine ⟨m, u, hw, hm, ?_⟩
  rw [← hm]
  rw [ZMod.val_natCast]; exact Nat.mod_le m n

theorem first_fusion_length (F : Finset (ZMod n)) {w : List Letter} {a : ZMod n}
    {r : FusionRecord (ZMod n)} {rest : List (FusionRecord (ZMod n))}
    (h : completeFusionLog F (singletonExecution n) w = r :: rest) (ha : r.left = {a}) :
    (-a).val + 1 ≤ w.length := by
  obtain ⟨m, u, rfl, -, hle⟩ := first_fusion_offset F h ha
  simp
  omega


/-! ## F1: carrier continuation forces a full turn

If a word starts from a source-ordered state with the marked atom of the left
parent at port 0 and port 1 empty (the state immediately after a fusion), and
ends with that atom again at port 0 while port 1 is occupied (ready for the next
fusion), then the intervening word contains at least `n` letters `p`, plus one
`p` for each backslide of the carrier. This is exactly the paper's F1, and is
`FusionLogAllR.actual_interFusion_rotation_lower_bound` restated for the notes.
-/

/-- F1 (abstract height form). -/
theorem carrier_continuation_rotation_bound
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (word : List Letter)
    (hn : 2 ≤ n) (hstartHole : s.placed 1 = none)
    (hendSite : (carrierHeightRun n 0 word : ZMod n) = 0)
    (hendOccupied : (run F s word).placed 1 ≠ none) :
    n + carrierDownSteps n 0 word ≤ word.count .p :=
  interFusion_rotation_lower_bound F s word hn hstartHole hendSite hendOccupied

/-- F1 (actual execution form). -/
theorem carrier_continuation_actual
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (word : List Letter)
    (a : ZMod n) (C D : Finset (ZMod n)) (hn : 2 ≤ n)
    (ordered : SourceOrdered s.placed)
    (hstart : s.placed 0 = some C) (haC : a ∈ C)
    (hstartHole : s.placed 1 = none)
    (hend : (run F s word).placed 0 = some D) (haD : a ∈ D)
    (hendOccupied : (run F s word).placed 1 ≠ none) :
    n + executionCarrierReturns F s a word ≤ word.count .p :=
  actual_interFusion_rotation_lower_bound F s word a C D hn ordered
    hstart haC hstartHole hend haD hendOccupied

/-! ## F3: tail rotations after the last fusion

At rank one the full packet leaves the last fusion at site 0. Reaching site `e`
then needs at least `e.val` letters `p` (plus any backslides).
-/

theorem tail_rotation_bound_at (word : List Letter) (e : ZMod n) (hn : 2 ≤ n)
    (hendSite : (carrierHeightRun n 0 word : ZMod n) = e) :
    e.val + carrierDownSteps n 0 word ≤ word.count .p := by
  have hmod := congrArg ZMod.val hendSite
  have hheight := Nat.mod_le (carrierHeightRun n 0 word) n
  have hbalance := carrierHeightRun_balance n 0 hn word
  -- hmod: (carrierHeightRun).val % n wait - val of cast
  simp only [ZMod.val_natCast] at hmod
  -- hendSite as ℕ: height ≡ e.val (mod n), and we want height ≥ e.val with downs
  -- From balance: height + downs = #p (starting at 0)
  -- From hendSite: (height : ZMod) = e, so height % n = e.val, so height ≥ e.val
  have hge : e.val ≤ carrierHeightRun n 0 word := by
    have : (carrierHeightRun n 0 word : ZMod n).val = e.val := by
      rw [hendSite]
    rw [ZMod.val_natCast] at this
    have := Nat.mod_le (carrierHeightRun n 0 word) n
    -- this: height % n = e.val, so e.val ≤ height
    omega
  omega

/-- F3 (actual execution form) for a general endpoint `e`. -/
theorem tail_rotation_actual_at
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (word : List Letter)
    (a e : ZMod n) (C D : Finset (ZMod n)) (hn : 2 ≤ n)
    (ordered : SourceOrdered s.placed)
    (hstart : s.placed 0 = some C) (haC : a ∈ C)
    (hend : (run F s word).placed e = some D) (haD : a ∈ D) :
    e.val + executionCarrierReturns F s a word ≤ word.count .p := by
  obtain ⟨lift, hplaced⟩ := ordered
  have hsource := (placementOfMap_some_iff lift.position 0 C).mp (hplaced ▸ hstart)
  have hsite : lift.position a = (0 : ℕ) :=
    by simpa using (mem_sourceFiber lift.position a 0).mp (hsource.1.symm ▸ haC)
  have hendSite := carrierHeightRun_site F s lift.position a e 0 word D hn
    hplaced hsite hend haD
  rw [executionCarrierReturns_eq_height F s lift.position a 0 hn hplaced hsite word]
  exact tail_rotation_bound_at word e hn hendSite

end FusionLogEn
