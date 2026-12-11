import FusionLogEn.RankOneInterval
import FusionLogEn.Forcing

/-! # Lemma 2.1 geometry fragments

**Lean now.**
* `IsCyclicInterval`, `ConsecutivePortAdjacent`, `CyclicAdjacent`.
* Seed / rotate preserve `CyclicAdjacent`; `completeFusionLog_first_isInterval`.
* `cyclicAdjacent_fusion_record`, `CyclicAdjacent.fusion_cyclic`.
* `IntervalChained` (cyclic + adjacency across holes), seed / rotate /
  `toCyclicAdjacent`; `IntervalChained.fusion_record`.
* `run_pWord_intervalChained`, `first_defect_after_rotations_isInterval`.
* Helpers: `cyclicInterval_start_unique`, `cyclicInterval_eq_card`,
  `cyclicInterval_adjacent_disjoint`, `fusionPlacement_*`.

**∀ attainable rank-1 `D ≤ R`:** Lean as `forall_attainable_rank_one_distance_le_R`
(see `ParseIntervalLog.lean`; reordering-tolerant forest parse). Remaining for full
Theorem A: flow finishing `s ≥ 2`, F2, per-rank `M(s)`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

/-- A finset is a nonempty cyclic interval of length `≤ n`. -/
def IsCyclicInterval (B : Finset (ZMod n)) : Prop :=
  ∃ (a : ZMod n) (k : ℕ), 0 < k ∧ k ≤ n ∧ B = cyclicInterval a k

theorem singleton_isCyclicInterval (x : ZMod n) :
    IsCyclicInterval ({x} : Finset (ZMod n)) := by
  refine ⟨x, 1, by omega, ?_, (cyclicInterval_one x).symm⟩
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))

theorem cyclicInterval_isCyclicInterval (a : ZMod n) {k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) :
    IsCyclicInterval (cyclicInterval a k) :=
  ⟨a, k, hk0, hkn, rfl⟩

/-- Port-neighbour packets are atom-adjacent cyclic intervals. -/
def ConsecutivePortAdjacent (s : Placement n (Finset (ZMod n))) : Prop :=
  ∀ (q : ZMod n) (U V : Finset (ZMod n)),
    s q = some U → s (q + 1) = some V →
      ∃ (a : ZMod n) (kU kV : ℕ),
        0 < kU ∧ kU < n ∧ 0 < kV ∧ kU + kV ≤ n ∧
          U = cyclicInterval a kU ∧
          V = cyclicInterval (a + (kU : ZMod n)) kV

/-- Packets are cyclic; consecutive ports are atom-adjacent. -/
structure CyclicAdjacent (s : Placement n (Finset (ZMod n))) : Prop where
  cyclic : ∀ q B, s q = some B → IsCyclicInterval B
  adjacent : ConsecutivePortAdjacent s

theorem seed_cyclicAdjacent (hn : 2 ≤ n) :
    CyclicAdjacent (singletonExecution n).placed := by
  refine ⟨?_, ?_⟩
  · intro q B hq
    have h := singleton_seed_at (n := n) q
    have : B = {q} := Option.some.inj (hq.symm.trans h)
    subst this; exact singleton_isCyclicInterval q
  · intro q U V hU hV
    have hU' := singleton_seed_at (n := n) q
    have hV' := singleton_seed_at (n := n) (q + 1)
    have hbU : U = {q} := Option.some.inj (hU.symm.trans hU')
    have hbV : V = {q + 1} := Option.some.inj (hV.symm.trans hV')
    subst hbU; subst hbV
    refine ⟨q, 1, 1, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact (cyclicInterval_one q).symm
    · have : q + (1 : ℕ) = q + 1 := by simp
      simpa [this] using (cyclicInterval_one (q + 1)).symm

theorem CyclicAdjacent.rotate {s : Placement n (Finset (ZMod n))}
    (h : CyclicAdjacent s) (j : ZMod n) :
    CyclicAdjacent (rotate j s) := by
  refine ⟨fun q B hq => h.cyclic (q - j) B hq, ?_⟩
  intro q U V hU hV
  have hU' : s (q - j) = some U := hU
  have hV' : s (q + 1 - j) = some V := hV
  have heq : q + 1 - j = (q - j) + 1 := by ring
  rw [heq] at hV'
  exact h.adjacent (q - j) U V hU' hV'

/-- Fusion at occupied ports `0,1` in a `CyclicAdjacent` state is an interval record. -/
theorem cyclicAdjacent_fusion_record {s : Placement n (Finset (ZMod n))}
    (h : CyclicAdjacent s) {U V : Finset (ZMod n)}
    (hU : s 0 = some U) (hV : s 1 = some V) :
    IsIntervalFusionRecord ⟨U, V, U ∪ V⟩ := by
  obtain ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum, rfl, rfl⟩ :=
    h.adjacent 0 U V hU (by simpa using hV)
  refine isIntervalFusionRecord_of_cyclic a kU kV hkU0 hkUn hkV0 hsum
    ⟨cyclicInterval a kU, cyclicInterval (a + (kU : ZMod n)) kV,
      cyclicInterval a kU ∪ cyclicInterval (a + (kU : ZMod n)) kV⟩
    rfl rfl ?_
  -- goal: U ∪ V = cyclicInterval a (kU+kV)
  exact cyclicInterval_union a kU kV

/-- Every record produced by `completeFusionLog` has `result = left ∪ right`. -/
theorem fusionRecord_result_eq_union (r : FusionRecord (ZMod n))
    (H : List (FusionRecord (ZMod n))) (w : List Letter)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (hH : completeFusionLog F s w = H) (hr : r ∈ H) :
    r.result = r.left ∪ r.right := by
  subst hH
  induction w generalizing s with
  | nil => cases hr
  | cons letter rest ih =>
      cases letter with
      | p =>
          exact ih _ hr
      | d =>
          match h0 : s.placed 0, h1 : s.placed 1 with
          | some A, some B =>
              simp only [completeFusionLog, h0, h1, List.mem_cons] at hr
              rcases hr with rfl | hr
              · rfl
              · exact ih _ hr
          | none, _ =>
              simp only [completeFusionLog, h0] at hr
              exact ih _ hr
          | some _, none =>
              simp only [completeFusionLog, h0, h1] at hr
              exact ih _ hr

/-- The first fusion record of any word from the seed is an interval digon. -/
theorem completeFusionLog_first_isInterval (hn : 2 ≤ n) (F : Finset (ZMod n))
    {w : List Letter} {r : FusionRecord (ZMod n)}
    {rest : List (FusionRecord (ZMod n))}
    (h : completeFusionLog F (singletonExecution n) w = r :: rest) :
    IsIntervalFusionRecord r := by
  obtain ⟨m, u, hw, hl, hr⟩ := first_fusion_shape F h
  have hres : r.result = r.left ∪ r.right :=
    fusionRecord_result_eq_union r (r :: rest) w F (singletonExecution n) h
      (by simp)
  cases r with | mk L R Res =>
  change L = {-(m : ZMod n)} at hl
  change R = {1 - (m : ZMod n)} at hr
  change Res = L ∪ R at hres
  subst hl; subst hr; subst hres
  have hadj : (1 : ZMod n) - (m : ZMod n) = -(m : ZMod n) + 1 := by ring
  refine isIntervalFusionRecord_of_cyclic (-(m : ZMod n)) 1 1
    (by omega) (by omega) (by omega) (by omega) _ ?_ ?_ ?_
  · simp [cyclicInterval_one]
  · simp [Nat.cast_one, hadj, cyclicInterval_one]
  · -- result = union = cyclicInterval (-m) 2
    have hunion := cyclicInterval_union (-(m : ZMod n)) 1 1
    simp only [Nat.cast_one] at hunion
    rw [← hadj] at hunion
    simpa [Finset.union_comm, cyclicInterval_one] using hunion

/-- After `k` leading rotations the placement is still `CyclicAdjacent`. -/
theorem run_pWord_cyclicAdjacent (hn : 2 ≤ n) (F : Finset (ZMod n)) (k : ℕ) :
    CyclicAdjacent (run F (singletonExecution n) (pWord k)).placed := by
  have hrun := run_pWord F (singletonExecution n) k
  rw [hrun]
  exact (seed_cyclicAdjacent hn).rotate (k : ZMod n)


/-- Packets are cyclic intervals; adjacency across holes; pairwise disjoint. -/
structure IntervalChained (s : Placement n (Finset (ZMod n))) : Prop where
  cyclic : ∀ q B, s q = some B → IsCyclicInterval B
  chained : ∀ (q : ZMod n) (U V : Finset (ZMod n)) (k : ℕ),
    0 < k → k < n →
    s q = some U →
    s (q + (k : ZMod n)) = some V →
    (∀ i : ℕ, 1 ≤ i → i < k → s (q + (i : ZMod n)) = none) →
    ∃ (a : ZMod n) (kU kV : ℕ),
      0 < kU ∧ kU < n ∧ 0 < kV ∧ kU + kV ≤ n ∧
        U = cyclicInterval a kU ∧
        V = cyclicInterval (a + (kU : ZMod n)) kV
  disjoint : ∀ q₁ q₂ B₁ B₂, q₁ ≠ q₂ →
    s q₁ = some B₁ → s q₂ = some B₂ → Disjoint B₁ B₂

theorem IntervalChained.toCyclicAdjacent (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))}
    (h : IntervalChained s) : CyclicAdjacent s := by
  refine ⟨h.cyclic, ?_⟩
  intro q U V hU hV
  exact h.chained q U V 1 (by omega) (by omega) hU (by simpa using hV)
    (fun _ hi hik => by omega)

theorem seed_intervalChained (hn : 2 ≤ n) :
    IntervalChained (singletonExecution n).placed := by
  refine ⟨(seed_cyclicAdjacent hn).cyclic, ?_, ?_⟩
  · intro q U V k hk0 hkn hU hV hholes
    have hbU : U = {q} :=
      Option.some.inj (hU.symm.trans (singleton_seed_at (n := n) q))
    have hbV : V = {q + (k : ZMod n)} :=
      Option.some.inj
        (hV.symm.trans (singleton_seed_at (n := n) (q + (k : ZMod n))))
    subst hbU; subst hbV
    have hk1 : k = 1 := by
      by_contra hkne
      have hempty : (singletonExecution n).placed (q + (1 : ZMod n)) = none := by
        simpa using hholes 1 (by omega) (by omega)
      have hocc := singleton_seed_at (n := n) (q + (1 : ZMod n))
      exact Option.some_ne_none _ (hocc.symm.trans hempty)
    subst hk1
    refine ⟨q, 1, 1, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact (cyclicInterval_one q).symm
    · have : q + (1 : ℕ) = q + 1 := by simp
      simpa [this] using (cyclicInterval_one (q + 1)).symm
  · intro q₁ q₂ B₁ B₂ hne h1 h2
    have hb1 : B₁ = {q₁} :=
      Option.some.inj (h1.symm.trans (singleton_seed_at (n := n) q₁))
    have hb2 : B₂ = {q₂} :=
      Option.some.inj (h2.symm.trans (singleton_seed_at (n := n) q₂))
    subst hb1; subst hb2
    exact Finset.disjoint_singleton.2 hne

theorem IntervalChained.rotate {s : Placement n (Finset (ZMod n))}
    (h : IntervalChained s) (j : ZMod n) :
    IntervalChained (rotate j s) := by
  refine ⟨fun q B hq => h.cyclic (q - j) B hq, ?_, ?_⟩
  · intro q U V k hk0 hkn hU hV hholes
    have hV' : s (q + (k : ZMod n) - j) = some V := hV
    have heq : q + (k : ZMod n) - j = (q - j) + (k : ZMod n) := by ring
    rw [heq] at hV'
    have hholes' : ∀ i, 1 ≤ i → i < k →
        s ((q - j) + (i : ZMod n)) = none := by
      intro i hi hik
      have := hholes i hi hik
      change s (q + (i : ZMod n) - j) = none at this
      convert this using 2; ring
    exact h.chained (q - j) U V k hk0 hkn hU hV' hholes'
  · intro q₁ q₂ B₁ B₂ hne h1 h2
    exact h.disjoint (q₁ - j) (q₂ - j) B₁ B₂
      (fun h' => hne (sub_left_inj.mp h')) h1 h2

private theorem zmod_one_ne_zero' (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h; have := ZMod.one_eq_zero_iff.mp h; omega

theorem fusionPlacement_both (s : Placement n (Finset (ZMod n)))
    {U V : Finset (ZMod n)} (hU : s 0 = some U) (hV : s 1 = some V) :
    fusionPlacement s 0 = some (U ∪ V) := by
  simp [fusionPlacement, hU, hV]

theorem fusionPlacement_port1_none (hn : 2 ≤ n) (s : Placement n (Finset (ZMod n))) :
    fusionPlacement s 1 = none := by
  simp [fusionPlacement, zmod_one_ne_zero' hn]

theorem fusionPlacement_slide (hn : 2 ≤ n) (s : Placement n (Finset (ZMod n)))
    {V : Finset (ZMod n)} (h0 : s 0 = none) (h1 : s 1 = some V) :
    fusionPlacement s 0 = some V ∧ fusionPlacement s 1 = none := by
  refine ⟨by simp [fusionPlacement, h0, h1], fusionPlacement_port1_none hn s⟩

/-- Lengths of three pairwise-disjoint cyclic intervals sum to ≤ n. -/
theorem cyclicInterval_triple_card_le (a b c : ZMod n)
    {kW kU kV : ℕ} (hkW : kW ≤ n) (hkU : kU ≤ n) (hkV : kV ≤ n)
    (hWU : Disjoint (cyclicInterval a kW) (cyclicInterval b kU))
    (hWV : Disjoint (cyclicInterval a kW) (cyclicInterval c kV))
    (hUV : Disjoint (cyclicInterval b kU) (cyclicInterval c kV)) :
    kW + kU + kV ≤ n := by
  have hWU' : (cyclicInterval a kW ∪ cyclicInterval b kU).card = kW + kU := by
    rw [Finset.card_union_of_disjoint hWU, cyclicInterval_card a hkW,
      cyclicInterval_card b hkU]
  have hdisj :
      Disjoint (cyclicInterval a kW ∪ cyclicInterval b kU) (cyclicInterval c kV) :=
    Finset.disjoint_union_left.2 ⟨hWV, hUV⟩
  have hcard :
      ((cyclicInterval a kW ∪ cyclicInterval b kU) ∪ cyclicInterval c kV).card =
        kW + kU + kV := by
    rw [Finset.card_union_of_disjoint hdisj, hWU', cyclicInterval_card c hkV]
  have hle := Finset.card_le_univ
    ((cyclicInterval a kW ∪ cyclicInterval b kU) ∪ cyclicInterval c kV)
  rw [hcard, ZMod.card n] at hle
  exact hle

theorem CyclicAdjacent.fusion_cyclic (hn : 2 ≤ n) {s : Placement n (Finset (ZMod n))}
    (h : CyclicAdjacent s) {U V : Finset (ZMod n)}
    (hU : s 0 = some U) (hV : s 1 = some V) :
    ∀ q B, fusionPlacement s q = some B → IsCyclicInterval B := by
  obtain ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum, rfl, rfl⟩ :=
    h.adjacent 0 U V hU (by simpa using hV)
  have hunion := cyclicInterval_union a kU kV
  have hf0 : fusionPlacement s 0 = some (cyclicInterval a (kU + kV)) := by
    simpa [hunion] using fusionPlacement_both s hU hV
  have hf1 := fusionPlacement_port1_none hn s
  intro q B hq
  by_cases hq0 : q = 0
  · subst q
    exact ⟨a, kU + kV, by omega, hsum, Option.some.inj (hq.symm.trans hf0)⟩
  · by_cases hq1 : q = 1
    · subst q; simp [hf1] at hq
    · rw [fusionPlacement_preserves_off_ports s q hq0 hq1] at hq
      exact h.cyclic q B hq

theorem IntervalChained.fusion_record (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s)
    {U V : Finset (ZMod n)} (hU : s 0 = some U) (hV : s 1 = some V) :
    IsIntervalFusionRecord ⟨U, V, U ∪ V⟩ :=
  cyclicAdjacent_fusion_record (h.toCyclicAdjacent hn) hU hV

/-- Disjointness after a real fusion. -/
theorem IntervalChained.fusion_disjoint (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s)
    {U V : Finset (ZMod n)} (hU : s 0 = some U) (hV : s 1 = some V) :
    ∀ q₁ q₂ B₁ B₂, q₁ ≠ q₂ →
      fusionPlacement s q₁ = some B₁ → fusionPlacement s q₂ = some B₂ →
      Disjoint B₁ B₂ := by
  obtain ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum, rfl, rfl⟩ :=
    h.chained 0 U V 1 (by omega) (by omega) hU (by simpa using hV)
      (fun _ hi hik => by omega)
  have hunion := cyclicInterval_union a kU kV
  have hf0 : fusionPlacement s 0 = some (cyclicInterval a (kU + kV)) := by
    simpa [hunion] using fusionPlacement_both s hU hV
  have hf1 := fusionPlacement_port1_none hn s
  intro q₁ q₂ B₁ B₂ hne h1 h2
  by_cases h10 : q₁ = 0
  · subst q₁
    have hB1 : B₁ = cyclicInterval a (kU + kV) :=
      Option.some.inj (h1.symm.trans hf0)
    have hq2ne1 : q₂ ≠ 1 := by intro hq2; subst q₂; simp [hf1] at h2
    have hq20 : q₂ ≠ 0 := Ne.symm hne
    have h2old : s q₂ = some B₂ := by
      rwa [fusionPlacement_preserves_off_ports s q₂ hq20 hq2ne1] at h2
    have dU := h.disjoint 0 q₂ _ B₂ (Ne.symm hq20) hU h2old
    have dV := h.disjoint 1 q₂ _ B₂ (Ne.symm hq2ne1) hV h2old
    subst hB1; rw [← hunion]
    exact Finset.disjoint_union_left.2 ⟨dU, dV⟩
  · by_cases h20 : q₂ = 0
    · subst h20
      have hq1ne1 : q₁ ≠ 1 := by intro hq1; subst q₁; simp [hf1] at h1
      have h1old : s q₁ = some B₁ := by
        rwa [fusionPlacement_preserves_off_ports s q₁ h10 hq1ne1] at h1
      have hB2 : B₂ = cyclicInterval a (kU + kV) :=
        Option.some.inj (h2.symm.trans hf0)
      have dU := h.disjoint q₁ 0 B₁ _ h10 h1old hU
      have dV := h.disjoint q₁ 1 B₁ _ hq1ne1 h1old hV
      subst hB2; rw [← hunion]
      exact Finset.disjoint_union_right.2 ⟨dU, dV⟩
    · have hq1ne1 : q₁ ≠ 1 := by intro hq1; subst q₁; simp [hf1] at h1
      have hq2ne1 : q₂ ≠ 1 := by intro hq2; subst q₂; simp [hf1] at h2
      have h1old : s q₁ = some B₁ := by
        rwa [fusionPlacement_preserves_off_ports s q₁ h10 hq1ne1] at h1
      have h2old : s q₂ = some B₂ := by
        rwa [fusionPlacement_preserves_off_ports s q₂ h20 hq2ne1] at h2
      exact h.disjoint q₁ q₂ B₁ B₂ hne h1old h2old

/-- Slide preserves cyclic + disjoint (packets only move). -/
theorem IntervalChained.slide_cyclic_disjoint (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s)
    {Wpkt : Finset (ZMod n)} (h0 : s 0 = none) (h1 : s 1 = some Wpkt) :
    (∀ q B, fusionPlacement s q = some B → IsCyclicInterval B) ∧
      (∀ q₁ q₂ B₁ B₂, q₁ ≠ q₂ →
        fusionPlacement s q₁ = some B₁ → fusionPlacement s q₂ = some B₂ →
        Disjoint B₁ B₂) := by
  have ⟨hf0, hf1⟩ := fusionPlacement_slide hn s h0 h1
  refine ⟨?_, ?_⟩
  · intro q B hq
    by_cases hq0 : q = 0
    · subst q
      have hB : B = Wpkt := Option.some.inj (hq.symm.trans hf0)
      rw [hB]; exact h.cyclic 1 Wpkt h1
    · by_cases hq1 : q = 1
      · subst q; simp [hf1] at hq
      · rw [fusionPlacement_preserves_off_ports s q hq0 hq1] at hq
        exact h.cyclic q B hq
  · intro q₁ q₂ B₁ B₂ hne hx1 hx2
    have hq1ne1 : q₁ ≠ 1 := by intro hneq; subst q₁; simp [hf1] at hx1
    have hq2ne1 : q₂ ≠ 1 := by intro hneq; subst q₂; simp [hf1] at hx2
    by_cases h10 : q₁ = 0
    · subst h10
      have hB1 : B₁ = Wpkt := Option.some.inj (hx1.symm.trans hf0)
      rw [hB1]
      have hq20 : q₂ ≠ 0 := Ne.symm hne
      have h2old : s q₂ = some B₂ := by
        rwa [fusionPlacement_preserves_off_ports s q₂ hq20 hq2ne1] at hx2
      exact h.disjoint 1 q₂ Wpkt B₂ (Ne.symm hq2ne1) h1 h2old
    · by_cases h20 : q₂ = 0
      · subst h20
        have hB2 : B₂ = Wpkt := Option.some.inj (hx2.symm.trans hf0)
        rw [hB2]
        have h1old : s q₁ = some B₁ := by
          rwa [fusionPlacement_preserves_off_ports s q₁ h10 hq1ne1] at hx1
        exact h.disjoint q₁ 1 B₁ Wpkt hq1ne1 h1old h1
      · have h1old : s q₁ = some B₁ := by
          rwa [fusionPlacement_preserves_off_ports s q₁ h10 hq1ne1] at hx1
        have h2old : s q₂ = some B₂ := by
          rwa [fusionPlacement_preserves_off_ports s q₂ h20 hq2ne1] at hx2
        exact h.disjoint q₁ q₂ B₁ B₂ hne h1old h2old

theorem run_pWord_intervalChained (hn : 2 ≤ n) (F : Finset (ZMod n)) (k : ℕ) :
    IntervalChained (run F (singletonExecution n) (pWord k)).placed := by
  have hrun := run_pWord F (singletonExecution n) k
  rw [hrun]
  exact (seed_intervalChained hn).rotate (k : ZMod n)

theorem first_defect_after_rotations_isInterval (hn : 2 ≤ n) (F : Finset (ZMod n))
    (k : ℕ) {U V : Finset (ZMod n)}
    (hU : (run F (singletonExecution n) (pWord k)).placed 0 = some U)
    (hV : (run F (singletonExecution n) (pWord k)).placed 1 = some V) :
    IsIntervalFusionRecord ⟨U, V, U ∪ V⟩ :=
  (run_pWord_intervalChained hn F k).fusion_record hn hU hV


/-- After a slide with hole at 0, the wrap pair `(-1,0)` is atom-adjacent
whenever both ports are occupied (via across-hole chain of length 2). -/
theorem IntervalChained.slide_wrap_adjacent (hn : 3 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s)
    {W V : Finset (ZMod n)}
    (h0 : s 0 = none) (h1 : s 1 = some V) (hW : s (-1) = some W) :
    ∃ (a : ZMod n) (kW kV : ℕ),
      0 < kW ∧ kW < n ∧ 0 < kV ∧ kW + kV ≤ n ∧
        W = cyclicInterval a kW ∧
        V = cyclicInterval (a + (kW : ZMod n)) kV := by
  have hneg : (-(1 : ZMod n) + (2 : ZMod n)) = (1 : ZMod n) := by ring
  have hholes : ∀ i : ℕ, 1 ≤ i → i < 2 →
      s ((-1 : ZMod n) + (i : ZMod n)) = none := by
    intro i hi hik
    have hi1 : i = 1 := by omega
    subst hi1
    have : (-1 : ZMod n) + (1 : ZMod n) = 0 := by ring
    simpa [this] using h0
  have hV' : s ((-1 : ZMod n) + (2 : ZMod n)) = some V := by rwa [hneg]
  exact h.chained (-1) W V 2 (by omega) (by omega) hW hV' hholes

/-- Slide preserves `ConsecutivePortAdjacent`. -/
theorem IntervalChained.slide_consecutive (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s)
    {Wpkt : Finset (ZMod n)} (h0 : s 0 = none) (h1 : s 1 = some Wpkt) :
    ConsecutivePortAdjacent (fusionPlacement s) := by
  have ⟨hf0, hf1⟩ := fusionPlacement_slide hn s h0 h1
  intro q X Y hX hY
  have hcyc := h.toCyclicAdjacent hn
  by_cases hq0 : q = 0
  · subst q; simp [hf1] at hY
  · by_cases hq1 : q = 1
    · subst q; simp [hf1] at hX
    · by_cases hy0 : q + 1 = 0
      · have hqneg : q = (-1 : ZMod n) := eq_neg_of_add_eq_zero_left hy0
        have hXold : s q = some X := by
          rwa [fusionPlacement_preserves_off_ports s q hq0 hq1] at hX
        have hXold' : s (-1) = some X := by rwa [hqneg] at hXold
        have hYeq : Y = Wpkt := by
          have : fusionPlacement s (q + 1) = some Wpkt := by rwa [hy0]
          exact Option.some.inj (hY.symm.trans this)
        have hn3 : 3 ≤ n := by
          by_contra hlt
          have hn2 : n = 2 := by omega
          have : q = (1 : ZMod n) := by
            rw [hqneg, show (-1 : ZMod n) = 1 by
              subst hn2; decide]
          exact hq1 this
        obtain ⟨a, kW, kV, hkW0, hkWn, hkV0, hsum, rfl, hVeq⟩ :=
          h.slide_wrap_adjacent hn3 h0 h1 hXold'
        refine ⟨a, kW, kV, hkW0, hkWn, hkV0, hsum, rfl, ?_⟩
        rw [hYeq, hVeq]
      · have hy1 : q + 1 ≠ 1 := by
          intro hqe; exact hq0 (by linear_combination hqe)
        have hXold : s q = some X := by
          rwa [fusionPlacement_preserves_off_ports s q hq0 hq1] at hX
        have hYold : s (q + 1) = some Y := by
          rwa [fusionPlacement_preserves_off_ports s (q + 1) hy0 hy1] at hY
        exact hcyc.adjacent q X Y hXold hYold

/-- Slide restores `CyclicAdjacent` + packet-disjointness. -/
theorem IntervalChained.slide_to_cyclicAdjacent (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s)
    {Wpkt : Finset (ZMod n)} (h0 : s 0 = none) (h1 : s 1 = some Wpkt) :
    CyclicAdjacent (fusionPlacement s) ∧
      (∀ q₁ q₂ B₁ B₂, q₁ ≠ q₂ →
        fusionPlacement s q₁ = some B₁ → fusionPlacement s q₂ = some B₂ →
        Disjoint B₁ B₂) := by
  have ⟨hcyc, hdisj⟩ := h.slide_cyclic_disjoint hn h0 h1
  exact ⟨⟨hcyc, h.slide_consecutive hn h0 h1⟩, hdisj⟩

/-!
### Exact remaining sublemmas for ∀ attainable rank-1 `D ≤ R`

1. **`IntervalChained.fusion`** — restore `chained` after a real fusion
   (wrap length: `cyclicInterval_triple_card_le` + `fusion_disjoint`).
2. **`IntervalChained.slide`** — restore full `chained` after a slide
   (`slide_consecutive` / `slide_to_cyclicAdjacent` already restore
   `CyclicAdjacent` + disjoint; arbitrary-gap `chained` is the gap).
3. **`IntervalChained.fusionPlacement`** by cases on ports `0,1`, then induct
   that every seed `completeFusionLog` record is an `IsIntervalFusionRecord`.
4. Parse length-`(n-1)` covering interval log → `IntervalTree` /
   `IsIntervalRankOneLog`, apply `forall_interval_rank_one_log_distance_le_R`.
-/

end FusionLogEn
