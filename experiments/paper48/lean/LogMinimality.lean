import IsolationProbe

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogCompression FusionLogReplay

variable {n : ℕ} [NeZero n]

def IsConstant (f : ZMod n → ZMod n) : Prop := ∀ a b, f a = f b

def LogCompatible (a b : RawSummary n) : Prop :=
  a.history = b.history ∧
    (a.position = b.position ∨ IsConstant a.position ∧ IsConstant b.position)

omit [NeZero n] in
private theorem ports_distinct (hn : 2 ≤ n) : (0 : ZMod n) ≠ 1 := by
  intro h
  have := ZMod.one_eq_zero_iff.mp h.symm
  omega

theorem effectiveEvent_of_constant (s : Execution n (ZMod n)) (f : ZMod n → ZMod n)
    (hs : s.placed = placementOfMap f) (hc : IsConstant f) (hn : 2 ≤ n) (a : Letter) :
    effectiveEvent s a = none := by
  cases a with
  | p => rfl
  | d =>
      cases h0 : placementOfMap f 0 with
      | none => simp [effectiveEvent, hs, h0]
      | some A =>
          cases h1 : placementOfMap f 1 with
          | none => simp [effectiveEvent, hs, h0, h1]
          | some B =>
              obtain ⟨hA, a, ha⟩ := (placementOfMap_some_iff f 0 A).mp h0
              obtain ⟨hB, b, hb⟩ := (placementOfMap_some_iff f 1 B).mp h1
              have ha' := (mem_sourceFiber f a 0).mp (hA.symm ▸ ha)
              have hb' := (mem_sourceFiber f b 1).mp (hB.symm ▸ hb)
              exact (ports_distinct hn (ha'.symm.trans ((hc a b).trans hb'))).elim

theorem eventTrace_of_constant (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (f : ZMod n → ZMod n) (hs : s.placed = placementOfMap f)
    (hc : IsConstant f) (hn : 2 ≤ n) (word : Word) :
    eventTrace F s word = [] := by
  induction word generalizing s f with
  | nil => rfl
  | cons a v ih =>
      have hnext : IsConstant (forwardMapStep f a) := by
        intro x y
        cases a with
        | p => exact congrArg (· + 1) (hc x y)
        | d => exact congrArg collapsePosition (hc x y)
      have he := effectiveEvent_of_constant s f hs hc hn a
      have ht := ih (step F s a) (forwardMapStep f a)
        (step_placementOfMap F s f a hn hs) hnext
      simp [eventTrace, he, ht]

theorem suffix_history_of_constant (F : Finset (ZMod n)) (x v : Word)
    (hn : 2 ≤ n) (hc : IsConstant (summarize F x).position) :
    (summarize F (x ++ v)).history = (summarize F x).history := by
  change eventTrace F (singletonExecution n) (x ++ v) = eventTrace F (singletonExecution n) x
  rw [eventTrace_append, eventTrace_of_constant _ _ _ (summarize_placed F x hn) hc hn]
  simp

def probeEvent (F : Finset (ZMod n)) (x v : Word) : Option (FusionRecord (ZMod n)) :=
  effectiveEvent (run F (singletonExecution n) (x ++ v)) .d

theorem suffix_defect_history (F : Finset (ZMod n)) (x v : Word) :
    (summarize F (x ++ (v ++ [.d]))).history =
      (summarize F (x ++ v)).history ++ (probeEvent F x v).toList := by
  rw [← List.append_assoc]
  change eventTrace F (singletonExecution n) ((x ++ v) ++ [.d]) = _
  rw [eventTrace_append]
  simp [summarize, probeEvent, eventTrace]

theorem probeEvent_eq_of_two_reads (F : Finset (ZMod n)) (x y v : Word)
    (h : (summarize F (x ++ v)).history = (summarize F (y ++ v)).history)
    (hd : (summarize F (x ++ (v ++ [.d]))).history =
      (summarize F (y ++ (v ++ [.d]))).history) :
    probeEvent F x v = probeEvent F y v := by
  rw [suffix_defect_history, suffix_defect_history, h] at hd
  have he := List.append_cancel_left hd
  cases hx : probeEvent F x v <;> cases hy : probeEvent F y v <;> simp_all

theorem probeEvent_of_constant (F : Finset (ZMod n)) (x v : Word)
    (hn : 2 ≤ n) (hc : IsConstant (summarize F x).position) :
    probeEvent F x v = none := by
  apply effectiveEvent_of_constant _ (summarize F (x ++ v)).position
    (summarize_placed F (x ++ v) hn) _ hn
  change IsConstant (wordMap (x ++ v))
  rw [wordMap_append]
  intro a b
  exact congrArg (wordMap v) (hc a b)

/-- After isolating a site, the final defect reads its original packet.
A nonconstant original map supplies the other parent when needed. -/
theorem isolate_reads_packet (F : Finset (ZMod n)) (x : Word) (q : ZMod n)
    (hn : 3 ≤ n) (hc : ¬ IsConstant (summarize F x).position) :
    (probeEvent F x (isolateWord q)).map FusionRecord.left =
      placementOfMap (summarize F x).position q := by
  let f := (summarize F x).position
  let g := fun a : ZMod n => if f a = q then (0 : ZMod n) else 1
  have hg : (summarize F (x ++ isolateWord q)).position = g := by
    funext a
    change wordMap (x ++ isolateWord q) a = _
    rw [wordMap_append, Function.comp_apply, isolateWordMap _ _ hn]
    rfl
  have h0 : sourceFiber g 0 = sourceFiber f q := by
    ext a
    simp only [mem_sourceFiber]
    by_cases h : f a = q <;> simp [g, h, (ports_distinct (by omega : 2 ≤ n)).symm]
  have h1 : (sourceFiber g 1).Nonempty := by
    have : ∃ a, f a ≠ q := by
      by_contra! hs
      apply hc
      intro a b
      exact (hs a).trans (hs b).symm
    obtain ⟨a, ha⟩ := this
    exact ⟨a, (mem_sourceFiber g a 1).mpr (if_neg ha)⟩
  unfold probeEvent
  change (effectiveEvent _ _).map FusionRecord.left = placementOfMap f q
  simp only [effectiveEvent, summarize_placed F _ (by omega : 2 ≤ n), hg, placementOfMap,
    h0, if_pos h1]
  by_cases hp : (sourceFiber f q).Nonempty <;> simp [hp]

theorem map_eq_of_placement_eq (f g : ZMod n → ZMod n)
    (h : ∀ q, placementOfMap f q = placementOfMap g q) : f = g := by
  funext a
  let q := f a
  have hf : placementOfMap f q = some (sourceFiber f q) :=
    (placementOfMap_some_iff f q _).mpr ⟨rfl, ⟨a, (mem_sourceFiber f a q).mpr rfl⟩⟩
  have hg := (placementOfMap_some_iff g q _).mp ((h q).symm.trans hf)
  exact ((mem_sourceFiber g a q).mp (hg.1.symm ▸ (mem_sourceFiber f a q).mpr rfl)).symm

def SiteProbe (v : Word) : Prop :=
  v = [] ∨ ∃ q : ZMod n, v = isolateWord q ∨ v = isolateWord q ++ [Letter.d]

theorem logCompatible_of_siteProbe_agreement (F : Finset (ZMod n)) (x y : Word)
    (hn : 3 ≤ n)
    (agree : ∀ v : Word, SiteProbe (n := n) v →
      (summarize F (x ++ v)).history = (summarize F (y ++ v)).history) :
    LogCompatible (summarize F x) (summarize F y) := by
    have hlog : (summarize F x).history = (summarize F y).history := by
      simpa using agree [] (Or.inl rfl)
    have he (q : ZMod n) : probeEvent F x (isolateWord q) = probeEvent F y (isolateWord q) := by
      apply probeEvent_eq_of_two_reads
      · exact agree _ (Or.inr ⟨q, Or.inl rfl⟩)
      · exact agree _ (Or.inr ⟨q, Or.inr rfl⟩)
    have mixed (u v : Word) (hu : IsConstant (summarize F u).position)
        (hv : ¬ IsConstant (summarize F v).position)
        (heq : ∀ q : ZMod n, probeEvent F u (isolateWord q) = probeEvent F v (isolateWord q)) :
        False := by
      let q := (summarize F v).position 0
      have h := isolate_reads_packet F v q hn hv
      rw [← heq q, probeEvent_of_constant _ _ _ (by omega) hu] at h
      have hnone := (placementOfMap_none_iff (summarize F v).position q).mp h.symm
      have hm : (0 : ZMod n) ∈ sourceFiber (summarize F v).position q :=
        (mem_sourceFiber _ _ _).mpr rfl
      simp [hnone] at hm
    refine ⟨hlog, ?_⟩
    by_cases hx : IsConstant (summarize F x).position <;>
      by_cases hy : IsConstant (summarize F y).position
    · exact Or.inr ⟨hx, hy⟩
    · exact (mixed x y hx hy he).elim
    · exact (mixed y x hy hx (fun q => (he q).symm)).elim
    · left
      apply map_eq_of_placement_eq
      intro q
      rw [← isolate_reads_packet F x q hn hx, ← isolate_reads_packet F y q hn hy, he q]

theorem siteProbe_length {v : Word} (hn : 3 ≤ n) (hv : SiteProbe (n := n) v) :
    v.length ≤ 3 * n - 4 := by
  rcases hv with rfl | ⟨q, rfl | rfl⟩
  · simp
  · have hb := isolateWord_d_length q hn
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hb
    omega
  · exact isolateWord_d_length q hn

theorem right_history_of_logCompatible (F : Finset (ZMod n)) (x y v : Word)
    (hn : 2 ≤ n) (h : LogCompatible (summarize F x) (summarize F y)) :
    (summarize F (x ++ v)).history = (summarize F (y ++ v)).history := by
    rcases h with ⟨hlog, hm | ⟨hx, hy⟩⟩
    · rw [prefix_history F x v (by omega), prefix_history F y v (by omega), hlog, hm]
    · rw [suffix_history_of_constant F x v (by omega) hx,
        suffix_history_of_constant F y v (by omega) hy, hlog]

theorem bounded_right_agreement (F : Finset (ZMod n)) (x y : Word) (hn : 3 ≤ n) :
    (∀ v : Word, v.length ≤ 3 * n - 4 →
      (summarize F (x ++ v)).history = (summarize F (y ++ v)).history) ↔
      LogCompatible (summarize F x) (summarize F y) :=
  ⟨fun h => logCompatible_of_siteProbe_agreement F x y hn
      (fun v hv => h v (siteProbe_length hn hv)),
    fun h v _ => right_history_of_logCompatible F x y v (by omega) h⟩

theorem log_separating_probe (F : Finset (ZMod n)) (x y : Word) (hn : 3 ≤ n)
    (h : ¬ LogCompatible (summarize F x) (summarize F y)) :
    ∃ v : Word, SiteProbe (n := n) v ∧ v.length ≤ 3 * n - 4 ∧ RightSeparates F x y v := by
  have sep : ∃ v : Word, SiteProbe (n := n) v ∧ RightSeparates F x y v := by
    by_contra! hall
    exact h (logCompatible_of_siteProbe_agreement F x y hn (fun v hv => not_not.mp (hall v hv)))
  obtain ⟨v, hv, hsep⟩ := sep
  exact ⟨v, hv, siteProbe_length hn hv, hsep⟩

theorem all_rank_log_minimality (F : Finset (ZMod n)) (x y : Word) (hn : 3 ≤ n) :
    (∀ u v : Word, ¬ TwoSidedSeparates F x y u v) ↔
      LogCompatible (summarize F x) (summarize F y) := by
  constructor
  · intro h
    apply (bounded_right_agreement F x y hn).mp
    intro v _
    exact not_not.mp (h [] v)
  · intro h u v hsep
    have hr := rightSeparates_of_twoSidedSeparates F (by omega) hsep
    exact hr (right_history_of_logCompatible F x y v (by omega) h)

end HistoryContextAlgebra
