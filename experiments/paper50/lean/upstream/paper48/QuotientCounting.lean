import XLVRankBridge

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogReplay FusionLogSchedule FusionLogEnumeration
open scoped BigOperators

variable {n : ℕ} [NeZero n]

def summaryRank (a : RawSummary n) : ℕ := (Finset.univ.image a.position).card

theorem packetRank_placementOfMap (f : ZMod n → ZMod n) :
    packetRank (placementOfMap f) = (Finset.univ.image f).card := by
  rw [packetRank_eq_occupied]
  · congr 1
    ext q
    simp only [occupiedSites, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      placementOfMap_none_iff, ← Finset.nonempty_iff_ne_empty, Finset.mem_image]
    simp [Finset.Nonempty, mem_sourceFiber]
  · intro q r A hq hr
    obtain ⟨hl, a, ha⟩ := (placementOfMap_some_iff f q A).mp hq
    have hb := (placementOfMap_some_iff f r A).mp hr
    have hqa := (mem_sourceFiber f a q).mp (hl.symm ▸ ha)
    have hra := (mem_sourceFiber f a r).mp (hb.1.symm ▸ ha)
    exact hqa.symm.trans hra

theorem summaryRank_pos (a : RawSummary n) : 0 < summaryRank a :=
  Finset.card_pos.mpr ⟨a.position 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem actual_summary_rank_add_length (F : Finset (ZMod n)) (w : Word) (hn : 3 ≤ n) :
    (summarize F w).history.length + summaryRank (summarize F w) = n := by
  have hj : JointlyAttainable F (singletonXLVStart n).execution
      (summarize F w).history (placementOfMap (summarize F w).position) :=
    ⟨w, rfl, summarize_placed F w (by omega)⟩
  simpa only [packetRank_placementOfMap, singletonCircle_rank, summaryRank] using
    jointlyAttainable_length_add_rank F (singletonXLVStart n) hn hj

abbrev ActualTerminalLogs (F : Finset (ZMod n)) :=
  {l : Log n // ∃ w : Word, (summarize F w).history = l ∧ IsConstant (summarize F w).position}

def terminalPlacement (n : ℕ) [NeZero n] : Placement n (Finset (ZMod n)) :=
  placementOfMap (fun _ => 0)

theorem terminalPlacement_rank :
    packetRank (terminalPlacement n) = 1 := by
  rw [terminalPlacement, packetRank_placementOfMap]
  exact (isConstant_iff_rank_one (fun _ : ZMod n => 0)).mp (fun _ _ => rfl)

theorem summarize_terminal_place (F : Finset (ZMod n)) (w : Word) (hn : 2 ≤ n)
    (hc : IsConstant (summarize F w).position) :
    ∃ v : Word, (summarize F v).history = (summarize F w).history ∧
      (run F (singletonExecution n) v).placed = terminalPlacement n := by
  let r := (-(summarize F w).position 0).val
  refine ⟨w ++ pWord r, suffix_history_of_constant F w _ hn hc, ?_⟩
  rw [summarize_placed F _ hn, terminalPlacement]
  congr 1
  funext a
  change wordMap (w ++ pWord r) a = 0
  rw [wordMap_append, Function.comp_apply, rotationWordMap]
  change (summarize F w).position a + (r : ZMod n) = 0
  rw [hc a 0, show (r : ZMod n) = -(summarize F w).position 0 from ZMod.natCast_zmod_val _]
  simp

noncomputable def terminalLogsEquivXLV (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    ActualTerminalLogs F ≃ RawActualLogFiber F (singletonXLVStart n) (terminalPlacement n) where
  toFun l := ⟨l.1, by
    obtain ⟨w, h, hc⟩ := l.2
    obtain ⟨v, hv, hp⟩ := summarize_terminal_place F w (by omega) hc
    exact ⟨v, hv.trans h, hp⟩⟩
  invFun l := ⟨l.1, by
    obtain ⟨w, h, hp⟩ := l.2
    have hx : (summarize F w).position = fun _ => 0 := by
      apply map_eq_of_placement_eq
      have he := (summarize_placed F w (by omega)).symm.trans hp
      exact congrFun he
    exact ⟨w, h, by rw [hx]; exact fun _ _ => rfl⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem terminalFiber_nonempty (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    Nonempty (RawActualLogFiber F (singletonXLVStart n) (terminalPlacement n)) := by
  let v := isolateWord (0 : ZMod n) ++ [Letter.d]
  have hm : (summarize F v).position = fun _ => 0 := by
    funext a
    change wordMap (isolateWord (0 : ZMod n) ++ [Letter.d]) a = 0
    rw [wordMap_append, Function.comp_apply, isolateWordMap _ _ hn]
    by_cases h : a = 0
    · simp only [if_pos h]
      change collapsePosition (0 : ZMod n) = 0
      simp [collapsePosition]
    · simp only [if_neg h]
      change collapsePosition (1 : ZMod n) = 0
      simp [collapsePosition]
  exact ⟨⟨(summarize F v).history, v, rfl, by
    rw [show (singletonXLVStart n).execution = singletonExecution n from rfl,
      summarize_placed F v (by omega), hm]
    rfl⟩⟩

theorem card_actualTerminalLogs (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    Nat.card (ActualTerminalLogs F) = n.factorial := by
  rw [Nat.card_congr (terminalLogsEquivXLV F hn)]
  let h := terminalFiber_nonempty F hn
  let := rawActualLogFiberFintypeOfReachable F (singletonXLVStart n) (terminalPlacement n) hn h
  rw [Nat.card_eq_fintype_card]
  have hc := card_rawActualLogFiber_of_reachable F (singletonXLVStart n) (terminalPlacement n) hn h
  rw [if_pos terminalPlacement_rank, singletonCircle_rank] at hc
  exact hc

abbrev VisibleRank (n : ℕ) := ↥(Finset.Icc 2 n)

/-- The minimal quotient retains all actual joints at visible ranks and
one copy of the actual log type at rank one. -/
noncomputable def actualMinimalEquivRankSlices (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    ActualTerminalLogs F ⊕ (Σ s : VisibleRank n, ActualRawSlice F (n - s.val)) ≃
      ActualMinimalSummary F := by
  classical
  let terminal (l : ActualTerminalLogs F) : ActualMinimalSummary F :=
    ⟨.terminal l.1, by
      obtain ⟨w, hw, hc⟩ := l.2
      exact ⟨w, by simp [minimize, hc, hw]⟩⟩
  let placed (p : Σ s : VisibleRank n, ActualRawSlice F (n - s.val)) : ActualMinimalSummary F :=
    ⟨.placed p.2.1, by
      obtain ⟨w, hw⟩ := p.2.2.2
      have hl := p.2.2.1
      have hr := actual_summary_rank_add_length F w hn
      rw [hw, hl] at hr
      have hs := Finset.mem_Icc.mp p.1.2
      refine ⟨w, ?_⟩
      rw [hw]
      have hc : ¬ IsConstant p.2.1.position := by
        intro h
        have h1 : summaryRank p.2.1 = 1 := (isConstant_iff_rank_one _).mp h
        omega
      simp [minimize, hc]⟩
  apply Equiv.ofBijective (Sum.elim terminal placed)
  constructor
  · intro x y eq
    have h := congrArg Subtype.val eq
    cases x with
    | inl x =>
        cases y with
        | inl y =>
            exact congrArg Sum.inl (Subtype.ext (MinimalSummary.terminal.inj h))
        | inr y => cases h
    | inr x =>
        cases y with
        | inl y => cases h
        | inr y =>
            obtain ⟨s, x⟩ := x
            obtain ⟨t, y⟩ := y
            have hab : x.1 = y.1 := MinimalSummary.placed.inj h
            have hl : x.1.history.length = n - s.val := x.2.1
            have hr : y.1.history.length = n - t.val := y.2.1
            have hsize : n - s.val = n - t.val :=
              hl.symm.trans ((congrArg (fun a : RawSummary n => a.history.length) hab).trans hr)
            have hs : 2 ≤ s.val ∧ s.val ≤ n := Finset.mem_Icc.mp s.2
            have ht : 2 ≤ t.val ∧ t.val ≤ n := Finset.mem_Icc.mp t.2
            have he : s = t := Subtype.ext (by omega)
            subst t
            exact congrArg Sum.inr (congrArg (Sigma.mk s) (Subtype.ext hab))
  · rintro ⟨s, w, rfl⟩
    by_cases hc : IsConstant (summarize F w).position
    · refine ⟨.inl ⟨(summarize F w).history, w, rfl, hc⟩, Subtype.ext ?_⟩
      change MinimalSummary.terminal _ = minimize _
      simp [minimize, hc]
    · let r := summaryRank (summarize F w)
      have hp : 0 < r := summaryRank_pos _
      have hr : (summarize F w).history.length + r = n := actual_summary_rank_add_length F w hn
      have h1 : r ≠ 1 := fun h => hc ((isConstant_iff_rank_one _).mpr h)
      let k : VisibleRank n := ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      refine ⟨.inr ⟨k, ⟨summarize F w, ?_, w, rfl⟩⟩, Subtype.ext ?_⟩
      · change (summarize F w).history.length = n - r
        omega
      · change MinimalSummary.placed _ = minimize _
        simp [minimize, hc]

/-- Exact count of the actual two-sided context quotient. Visible rank
counts and the fixed-endpoint rank-one fibre are imported from XLV. -/
theorem card_logContextQuotient (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    Nat.card (Quotient (logContextSetoid F)) =
      n.factorial + ∑ s : VisibleRank n,
        (n.factorial / s.val.factorial) * (s.val * Nat.choose n s.val) := by
  classical
  have hs (s : VisibleRank n) : 1 ≤ s.val ∧ s.val ≤ n := by
    have h := Finset.mem_Icc.mp s.2
    exact ⟨by omega, h.2⟩
  let _ : Finite (ActualTerminalLogs F) :=
    (Nat.card_pos_iff.mp (by rw [card_actualTerminalLogs F hn]; exact Nat.factorial_pos n)).2
  let _ : ∀ s : VisibleRank n, Finite (ActualRawSlice F (n - s.val)) := fun s =>
    (Nat.card_pos_iff.mp (by
      rw [card_actualRawSlice F s.val hn (hs s).1 (hs s).2]
      exact Nat.mul_pos (Nat.div_pos (Nat.factorial_le (hs s).2) (Nat.factorial_pos _))
        (Nat.mul_pos (hs s).1 (Nat.choose_pos (hs s).2)))).2
  rw [Nat.card_congr (contextQuotientEquivActualMinimal F hn),
      Nat.card_congr (actualMinimalEquivRankSlices F hn).symm,
      Nat.card_sum, Nat.card_sigma, card_actualTerminalLogs F hn]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact card_actualRawSlice F s.val hn (hs s).1 (hs s).2

end HistoryContextAlgebra
