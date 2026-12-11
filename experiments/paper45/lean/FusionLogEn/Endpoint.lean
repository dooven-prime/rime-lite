import FusionLogEn.Potential

/-! # The endpoint-only optimum `E_n = 3n - 4`

Paper XLV, §7: `E_n` is the minimum length of a word that sends the
singleton start to the literal rank-one endpoint (the full packet at site
`n-1`, every other site empty), with no condition on the fusion history.
The target uses the frozen execution semantics (`run`,
`singletonExecution`) and the endpoint `allREndpoint` of the all-R
development, so it is literally the endpoint of `RealizesAllR` without its
log condition.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Endpoint-only target: the literal final placement is the full packet at
site `n-1`.  The selected pair `F` only affects registration bookkeeping,
not placements; we use the same `allRSelectedPair n` as `RealizesAllR`. -/
def RealizesEndpoint (word : List Letter) : Prop :=
  (run (allRSelectedPair n) (singletonExecution n) word).placed = allREndpoint

/-- `RealizesAllR` is the endpoint target plus a log condition. -/
theorem RealizesAllR.realizesEndpoint {word : List Letter}
    (h : RealizesAllR (n := n) word) : RealizesEndpoint (n := n) word :=
  h.endpoint_eq

/-- The manuscript's word `V_n = d (p d)^(n-2) p^(n-1)` (7.1). -/
def vWord (n : ℕ) : List Letter := [.d] ++ pdWord (n - 2) ++ pWord (n - 1)

theorem vWord_length (hn : 2 ≤ n) : (vWord n).length = 3 * n - 4 := by
  simp [vWord, pdWord_length, pWord_length]
  omega

/-! ## Cover invariant -/

/-- Every atom lies in some packet. -/
def Covers (P : Placement n (Finset (ZMod n))) : Prop :=
  ∀ x : ZMod n, ∃ q A, P q = some A ∧ x ∈ A

theorem covers_step (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (a : Letter)
    (h : Covers s.placed) : Covers (step F s a).placed := by
  intro x
  obtain ⟨q, A, hq, hx⟩ := h x
  cases a with
  | p => exact ⟨q + 1, A, by simpa [step, rotate] using hq, hx⟩
  | d =>
      change ∃ q A, (stepDefect F s).placed q = some A ∧ x ∈ A
      rw [stepDefect_placed]
      by_cases hq0 : q = 0
      · subst hq0
        cases h1 : s.placed 1 with
        | none => exact ⟨0, A, by simp [fusionPlacement, hq, h1], hx⟩
        | some B => exact ⟨0, A ∪ B, by simp [fusionPlacement, hq, h1], by simp [hx]⟩
      · by_cases hq1 : q = 1
        · subst hq1
          cases h0 : s.placed 0 with
          | none => exact ⟨0, A, by simp [fusionPlacement, hq, h0], hx⟩
          | some B => exact ⟨0, B ∪ A, by simp [fusionPlacement, hq, h0], by simp [hx]⟩
        · exact ⟨q, A, by simp [fusionPlacement, hq0, hq1, hq], hx⟩

theorem covers_run (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (w : List Letter)
    (h : Covers s.placed) : Covers (run F s w).placed := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih => exact ih (step F s a) (covers_step F s a h)

theorem covers_singleton : Covers (singletonExecution n).placed :=
  fun x => ⟨x, {x}, rfl, Finset.mem_singleton_self x⟩

/-- The terminal site `n-1`. -/
abbrev lastSite (n : ℕ) : ZMod n := ((n - 1 : ℕ) : ZMod n)

theorem supp_allREndpoint : supp (allREndpoint (n := n)) = {lastSite n} := by
  ext q; simp [supp, allREndpoint]

/-- A covering placement with occupied set `{n-1}` is the literal endpoint. -/
theorem eq_allREndpoint_of_supp {P : Placement n (Finset (ZMod n))}
    (hc : Covers P) (hs : supp P = {lastSite n}) : P = allREndpoint := by
  funext q
  by_cases hq : q = lastSite n
  · subst hq
    have hmem : lastSite n ∈ supp P := by rw [hs]; simp
    rw [mem_supp, Option.isSome_iff_exists] at hmem
    obtain ⟨A, hA⟩ := hmem
    have huniv : A = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      obtain ⟨q', A', hq', hx⟩ := hc x
      have : q' ∈ supp P := by rw [mem_supp, hq']; rfl
      rw [hs, Finset.mem_singleton] at this
      subst this
      rw [hA] at hq'; cases hq'; exact hx
    simp [allREndpoint, hA, huniv]
  · have : q ∉ supp P := by rw [hs]; simpa using hq
    rw [mem_supp] at this
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    simp [allREndpoint, this]
    exact hq

theorem realizesEndpoint_iff_supp (hn : 2 ≤ n) (w : List Letter) :
    RealizesEndpoint (n := n) w ↔ sRun Finset.univ w = {lastSite n} := by
  unfold RealizesEndpoint
  rw [← supp_singletonExecution, ← supp_run hn (allRSelectedPair n)]
  constructor
  · intro h; rw [h, supp_allREndpoint]
  · intro h
    exact eq_allREndpoint_of_supp (covers_run _ _ _ covers_singleton) h

theorem pot_lastSite (hn : 2 ≤ n) : pot n {lastSite n} = 0 := by
  rw [pot_singleton, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp

/-! ## The word `V_n` on occupied sets -/

/-- `A j = {0} ∪ {q | j + 2 ≤ q}`: the occupied set after `d (pd)^j`. -/
def aSet (n : ℕ) [NeZero n] (j : ℕ) : Finset (ZMod n) :=
  Finset.univ.filter (fun q => q.val = 0 ∨ j + 2 ≤ q.val)

theorem val_sub_one_of_ne_zero (hn : 2 ≤ n) {q : ZMod n} (hq : q ≠ 0) :
    (q - 1).val = q.val - 1 := by
  have hv0 : q.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have h1 : (1 : ZMod n).val ≤ q.val := by rw [val_one_of hn]; omega
  rw [ZMod.val_sub h1, val_one_of hn]

theorem val_eq_one_iff (hn : 2 ≤ n) {q : ZMod n} : q.val = 1 ↔ q = 1 := by
  constructor
  · intro h; apply ZMod.val_injective; rw [h, val_one_of hn]
  · rintro rfl; exact val_one_of hn

theorem sRun_d_univ (hn : 2 ≤ n) : sRun (Finset.univ : Finset (ZMod n)) [.d] = aSet n 0 := by
  ext q
  simp only [sRun, List.foldl, sStep, Finset.mem_univ, if_true, aSet, Finset.mem_filter,
    true_and, Finset.mem_insert, Finset.mem_erase, and_true]
  rw [← ZMod.val_eq_zero (a := q)]
  by_cases h0 : q.val = 0
  · simp [h0]
  · have h1 : q ≠ 1 ↔ q.val ≠ 1 := by rw [Ne, Ne, val_eq_one_iff hn]
    rw [h1]; omega

theorem sRun_pd_aSet (hn : 2 ≤ n) (j : ℕ) :
    sRun (aSet n j) [.p, .d] = aSet n (j + 1) := by
  have h1mem : (1 : ZMod n) ∈ sStep (aSet n j) .p := by
    rw [mem_sStep_p]; simp [aSet]
  rw [sRun_cons, sRun_cons, sRun_nil]
  have hd : sStep (sStep (aSet n j) .p) .d =
      insert 0 ((sStep (aSet n j) .p).erase 1) := by
    exact if_pos h1mem
  rw [hd]
  ext q
  simp only [Finset.mem_insert, Finset.mem_erase, mem_sStep_p, aSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hv := val_sub_one_of_ne_zero hn hq0
    have hv0 : q.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have h1 : q = 1 ↔ q.val = 1 := (val_eq_one_iff hn).symm
    rw [hv]
    simp only [hq0, false_or, hv0]
    rw [Ne, h1]
    omega

theorem sRun_pdWord_aSet (hn : 2 ≤ n) (j k : ℕ) :
    sRun (aSet n j) (pdWord k) = aSet n (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pdWord, sRun_append, ih, sRun_pd_aSet hn]
      rfl

theorem aSet_last (hn : 2 ≤ n) : aSet n (n - 2) = {0} := by
  ext q
  simp only [aSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have := ZMod.val_lt q
  rw [← ZMod.val_eq_zero (a := q)]
  omega

theorem sRun_pWord_singleton (x : ZMod n) (k : ℕ) :
    sRun {x} (pWord k) = {x + (k : ZMod n)} := by
  induction k with
  | zero => simp [pWord, sRun_nil]
  | succ k ih =>
      rw [pWord, sRun_append, ih, sRun_cons, sRun_nil, sStep_p_singleton]
      push_cast; ring_nf

theorem sRun_vWord (hn : 2 ≤ n) : sRun (Finset.univ : Finset (ZMod n)) (vWord n) = {lastSite n} := by
  rw [vWord, sRun_append, sRun_append, sRun_d_univ hn, sRun_pdWord_aSet hn,
    Nat.zero_add, aSet_last hn, sRun_pWord_singleton, zero_add]

/-! ## Main theorems -/

/-- `V_n` reaches the literal endpoint. -/
theorem vWord_realizesEndpoint (hn : 2 ≤ n) : RealizesEndpoint (n := n) (vWord n) :=
  (realizesEndpoint_iff_supp hn _).mpr (sRun_vWord hn)

/-- Lower bound: every word reaching the literal endpoint has length `≥ 3n-4`. -/
theorem RealizesEndpoint.length_lower_bound (hn : 2 ≤ n) {w : List Letter}
    (h : RealizesEndpoint (n := n) w) : 3 * n - 4 ≤ w.length := by
  have hs := (realizesEndpoint_iff_supp hn w).mp h
  have := pot_le_sRun hn Finset.univ w
  rw [hs, pot_lastSite hn, pot_univ hn] at this
  omega

/-- Uniqueness: a word of length `3n-4` reaching the endpoint is `V_n`. -/
theorem RealizesEndpoint.eq_vWord_of_length (hn : 2 ≤ n) {w : List Letter}
    (h : RealizesEndpoint (n := n) w) (hlen : w.length = 3 * n - 4) : w = vWord n := by
  have hs := (realizesEndpoint_iff_supp hn w).mp h
  apply tight_word_unique hn Finset.univ w (vWord n)
  · rw [hlen, pot_univ hn]
  · rw [hs, pot_lastSite hn]
  · rw [vWord_length hn, pot_univ hn]
  · rw [sRun_vWord hn, pot_lastSite hn]

/-- `E_n`: the minimum endpoint-only length (manuscript §7). -/
noncomputable def En (n : ℕ) [NeZero n] : ℕ :=
  sInf {k | ∃ w : List Letter, RealizesEndpoint (n := n) w ∧ w.length = k}

/-- **Theorem.** `E_n = 3n - 4` (for every `n ≥ 2`; the manuscript's range
is `n ≥ 3`). -/
theorem En_eq (hn : 2 ≤ n) : En n = 3 * n - 4 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨vWord n, vWord_realizesEndpoint hn, vWord_length hn⟩
  · refine le_csInf ⟨(vWord n).length, vWord n, vWord_realizesEndpoint hn, rfl⟩ ?_
    rintro k ⟨w, hw, rfl⟩
    exact hw.length_lower_bound hn

/-- **Theorem.** `V_n` is the unique shortest endpoint word. -/
theorem endpoint_existsUnique_minimum_word (hn : 2 ≤ n) :
    ∃! w : List Letter, RealizesEndpoint (n := n) w ∧ w.length = 3 * n - 4 :=
  ⟨vWord n, ⟨vWord_realizesEndpoint hn, vWord_length hn⟩,
    fun _ hw => hw.1.eq_vWord_of_length hn hw.2⟩

/-- Exact distortion of forgetting history (7.2 as an equality):
`L_R(n) = 3n(n-1)/2 - 1` (all-R development) and `E_n = 3n - 4`. -/
theorem exact_distortion (hn : 3 ≤ n) :
    (∃! w : List Letter, RealizesAllR (n := n) w ∧ w.length = (3 * n * (n - 1)) / 2 - 1) ∧
    (∀ w : List Letter, RealizesAllR (n := n) w → (3 * n * (n - 1)) / 2 - 1 ≤ w.length) ∧
    En n = 3 * n - 4 :=
  ⟨allR_existsUnique_minimum_word hn, fun _ hw => hw.word_length_lower_bound hn,
    En_eq (by omega)⟩

end FusionLogEn
