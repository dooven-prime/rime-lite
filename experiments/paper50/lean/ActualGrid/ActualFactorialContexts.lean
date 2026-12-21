import ActualGrid.ActualRankFourProduct
import ComposableWitnessGeometry.FactorialLeftFactor

/-!
# Actual permutation contexts

A single rank-four log provides the named packets in every comparison.
Silent same-order routing moves those packets to the two marked boundaries.
-/

namespace ComposableWitnessGeometry.ActualFactorialContexts

open HistoryContextAlgebra RegisteredAbsorptionChains FusionLogEnumeration
  FusionLogCompression FusionLogReplay
open FixedWitnessSchedule ActualRankFourProduct FactorialLeftFactor

variable {n : ℕ} [NeZero n]

private def rankFourIndex (i : ZMod 4) : Fin 4 := ⟨i.val, ZMod.val_lt i⟩

private theorem rankFourIndex_injective : Function.Injective rankFourIndex :=
  fun _ _ h => ZMod.val_injective 4 (congrArg Fin.val h)

private theorem rankFourIndex_natCast (i : Fin 4) :
    rankFourIndex (i.val : ZMod 4) = i :=
  Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- The same four named packets at the two marked pairs, in the original
positive cyclic order. -/
private noncomputable def markedPlacement
    (hn : 4 ≤ n) {u v : Fin (variableCount (n := n))} (huv : u.val < v.val)
    (base : LegalNamedPlacement n 4 (ZMod n)) :
    LegalNamedPlacement n 4 (ZMod n) :=
  let position := markedSite hn u v ∘ rankFourIndex
  have hpos := (markedSite_injective hn huv).comp rankFourIndex_injective
  { placed := placementOfCycleBlocks base.block position
    position := position
    block := base.block
    position_injective := hpos
    placed_at := placementOfCycleBlocks_at base.block position hpos
    only_named := placementOfCycleBlocks_only_named base.block position
    block_nonempty := base.block_nonempty
    block_disjoint := base.block_disjoint
    atom_covered := base.atom_covered }

private theorem markedPlacement_positive
    (hn : 4 ≤ n) {u v : Fin (variableCount (n := n))} (huv : u.val < v.val)
    (base : LegalNamedPlacement n 4 (ZMod n)) :
    (markedPlacement hn huv base).PositivelyOrdered := by
  let target := markedPlacement hn huv base
  have position_val (i : ZMod 4) :
      (target.position i).val = markedSiteNat hn u v (rankFourIndex i) :=
    ZMod.val_natCast_of_lt (markedSiteNat_lt hn u v _)
  have hstrict {i j : ZMod 4} (hij : i.val < j.val) :
      (target.position i).val < (target.position j).val := by
    rw [position_val, position_val]
    exact markedSiteNat_strictMono hn huv hij
  have hfirst (j : ZMod 4) : (target.position 0).val ≤ (target.position j).val := by
    rcases Nat.eq_zero_or_pos j.val with hj | hj
    · rw [show j = 0 from ZMod.val_injective 4 (by simpa using hj)]
    · exact (hstrict (show (0 : ZMod 4).val < j.val by simpa using hj)).le
  intro k hk
  change target.offset k < target.offset (k + 1)
  rw [LegalNamedPlacement.offset, if_pos hk, ZMod.val_sub (hfirst _)]
  by_cases hnext : k + 1 < 4
  · rw [LegalNamedPlacement.offset, if_pos hnext, ZMod.val_sub (hfirst _)]
    have hstep : (target.position (k : ZMod 4)).val <
        (target.position ((k + 1 : ℕ) : ZMod 4)).val := by
      apply hstrict
      rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hnext]
      omega
    have hbase := hfirst (k : ZMod 4)
    omega
  · rw [LegalNamedPlacement.offset, if_neg hnext]
    exact (Nat.sub_le ..).trans_lt (ZMod.val_lt _)

/-- Every pair of variable boundaries admits an actual rank-four prefix with
the same history and the same four named packet fibres. -/
theorem exists_marked_prefix
    (F : Finset (ZMod n)) (hn : 4 ≤ n) (baseWord : Word)
    (base : LegalNamedPlacement n 4 (ZMod n)) (hpositive : base.PositivelyOrdered)
    (hplaced : (run F (singletonExecution n) baseWord).placed = base.placed)
    {u v : Fin (variableCount (n := n))} (huv : u.val < v.val) :
    ∃ prefixWord : Word,
      (summarize F prefixWord).history = (summarize F baseWord).history ∧
      summaryRank (summarize F prefixWord) = 4 ∧
      (∀ i : Fin 4, sourceFiber (summarize F prefixWord).position (markedSite hn u v i) =
        base.block (i.val : ZMod 4)) ∧
      (∀ x, ∃ i, (summarize F prefixWord).position x = markedSite hn u v i) := by
  let target := markedPlacement hn huv base
  let source := run F (singletonExecution n) baseWord
  obtain ⟨route, hroute, hfree⟩ := realize_same_oriented_placements F source base target
    (by omega) (by decide) hplaced ⟨rfl, hpositive, markedPlacement_positive hn huv base⟩
  let w := baseWord ++ route
  let M := (summarize F w).position
  have hrun : placementOfMap M = target.placed := by
    change placementOfMap (summarize F w).position = target.placed
    rw [← summarize_placed F w (by omega), show w = baseWord ++ route from rfl,
      run_append, hroute]
  have hfibre (i : Fin 4) : sourceFiber M (markedSite hn u v i) =
      base.block (i.val : ZMod 4) := by
    have hsite : target.position (i.val : ZMod 4) = markedSite hn u v i := by
      change markedSite hn u v (rankFourIndex (i.val : ZMod 4)) = markedSite hn u v i
      rw [rankFourIndex_natCast]
    have hat := target.placed_at (i.val : ZMod 4)
    rw [hsite, ← hrun] at hat
    exact ((placementOfMap_some_iff _ _ _).mp hat).1
  have himage (x : ZMod n) : ∃ i, M x = markedSite hn u v i := by
    obtain ⟨i, hi⟩ := target.atom_covered x
    let j := rankFourIndex i
    have hj : (j.val : ZMod 4) = i := @ZMod.natCast_zmod_val 4 _ i
    exact ⟨j, (mem_sourceFiber _ _ _).mp (by
      rw [hfibre, hj]
      exact hi)⟩
  have hrange : Finset.univ.image M = Finset.univ.image (markedSite hn u v) := by
    ext site
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := himage x
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := base.block_nonempty (i.val : ZMod 4)
      exact ⟨x, (mem_sourceFiber _ _ _).mp ((hfibre i).symm ▸ hx)⟩
  refine ⟨w, ?_, ?_, hfibre, himage⟩
  · change eventTrace F (singletonExecution n) (baseWord ++ route) =
      eventTrace F (singletonExecution n) baseWord
    rw [eventTrace_append, (eventTrace_eq_nil_iff F source route).mpr hfree, List.append_nil]
  · change (Finset.univ.image M).card = 4
    rw [hrange, Finset.card_image_of_injective _ (markedSite_injective hn huv)]
    simp

private theorem exists_named_rankFour_start (F : Finset (ZMod n)) (hn : 4 ≤ n) :
    ∃ (word : Word) (base : LegalNamedPlacement n 4 (ZMod n)),
      base.PositivelyOrdered ∧ (run F (singletonExecution n) word).placed = base.placed := by
  let edges : List (ZMod n) := (List.range (n - 4)).map (fun i : ℕ => (i : ZMod n))
  have hnodup : edges.Nodup := by
    exact List.Nodup.map_on (f := fun i : ℕ => (i : ZMod n)) (l := List.range (n - 4))
      (by
        intro i hi j hj hij
        simp only [List.mem_range] at hi hj
        have hval := congrArg ZMod.val hij
        rw [ZMod.val_natCast_of_lt (show i < n by omega),
          ZMod.val_natCast_of_lt (show j < n by omega)] at hval
        exact hval) List.nodup_range
  have hlength : edges.length = n - 4 := by simp [edges]
  obtain ⟨path, _⟩ := exists_schedule_of_deletions (singletonCircle n) edges hnodup
    (fun a _ => ActualSurvivorCut.singleton_boundary_mem a) (by
      rw [hlength, singletonCircle_rank]
      omega)
  obtain ⟨word, hlog⟩ := exists_word_of_schedule F (by omega) path
  let P := (run F (singletonExecution n) word).placed
  have horder : SourceOrdered P :=
    run_ordered F _ _ (by omega) singletonExecution_ordered
  have hcard : (placedBlocks P).card = 4 := by
    rw [← packetSet_eq_placedBlocks P horder]
    change packetRank P = 4
    rw [show P = placementOfMap (summarize F word).position from summarize_placed F word
      (by omega), packetRank_placementOfMap]
    have hledger := actual_summary_rank_add_length F word (by omega)
    rw [hlog, path.records_length, hlength] at hledger
    change summaryRank (summarize F word) = 4
    omega
  have hnaming (r : ℕ) [NeZero r] (hr : (placedBlocks P).card = r) :
      ∃ base : LegalNamedPlacement n r (ZMod n), base.PositivelyOrdered ∧ P = base.placed := by
    subst r
    exact ⟨canonicalLegalNamed P P horder horder rfl,
      canonicalLegalNamed_positive P P horder horder rfl, rfl⟩
  exact ⟨word, hnaming 4 hcard⟩

/-- Each permutation uses one schedule for realization, filtering and every
left-context comparison. -/
private noncomputable def witnessSchedule (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (variableCount (n := n)))) :
    Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length :=
  Classical.choose (exists_fixedWitnessSchedule π hn)

private theorem witnessSchedule_spec (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (variableCount (n := n)))) :
    (witnessSchedule hn π).deletions = fixedWitnessDeletions π hn ∧
      (witnessSchedule hn π).terminalCircle.rank = 1 :=
  Classical.choose_spec (exists_fixedWitnessSchedule π hn)

/-- The permutation witness is an actual XLVIII terminal summary. -/
noncomputable def terminalWitness (F : Finset (ZMod n)) (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (variableCount (n := n)))) : ActualMinimalSummary F := by
  let path := witnessSchedule hn π
  refine ⟨.terminal path.records, ?_⟩
  obtain ⟨w, hw⟩ := exists_word_of_schedule F (by omega) path
  have hconstant := isConstant_of_schedule_rank_one F (by omega) path
    (witnessSchedule_spec hn π).2 w hw
  exact ⟨w, by simp [minimize, hconstant, hw]⟩

/-- Actual summaries whose only retained datum is the complete terminal log. -/
def terminalSummaries (F : Finset (ZMod n)) : Set (ActualMinimalSummary F) :=
  {x | ∃ history, x.val = .terminal history}

theorem terminalWitness_mem_terminalSummaries (F : Finset (ZMod n)) (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (variableCount (n := n)))) :
    terminalWitness F hn π ∈ terminalSummaries F :=
  ⟨_, rfl⟩

/-- Chronological multiplication restricted to actual XLVIII summaries. -/
noncomputable def actualMul (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (x y : ActualMinimalSummary F) : ActualMinimalSummary F :=
  ⟨x.val.mul y.val, by
    obtain ⟨u, hu⟩ := x.property
    obtain ⟨v, hv⟩ := y.property
    exact ⟨u ++ v, (minimize_summarize_append F u v (by omega)).trans
      (congrArg₂ MinimalSummary.mul hu hv)⟩⟩

/-- The actual minimal summary represented by a raw word. -/
noncomputable def wordSummary (F : Finset (ZMod n)) (word : Word) :
    ActualMinimalSummary F :=
  ⟨minimize (summarize F word), word, rfl⟩

/-- Every terminal summary absorbs every right input. -/
theorem terminal_actualMul (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {terminal : ActualMinimalSummary F} (hterminal : terminal ∈ terminalSummaries F)
    (x : ActualMinimalSummary F) : actualMul F hn terminal x = terminal := by
  apply Subtype.ext
  change terminal.val.mul x.val = terminal.val
  obtain ⟨history, hhistory⟩ := hterminal
  rw [hhistory]
  rfl

/-- If two permutations agreed on all pair orders, their change of order
would be a strictly increasing self-map of a finite linear order. -/
private theorem exists_reversed_pair {m : ℕ} {σ τ : Equiv.Perm (Fin m)}
    (hne : σ ≠ τ) :
    ∃ u v : Fin m, u < v ∧
      ((σ.symm u < σ.symm v ∧ τ.symm v < τ.symm u) ∨
        (σ.symm v < σ.symm u ∧ τ.symm u < τ.symm v)) := by
  by_contra hnone
  have hmono : StrictMono (τ.symm ∘ σ) := by
    intro i j hij
    have hsites : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    by_contra! hback
    change τ.symm (σ j) ≤ τ.symm (σ i) at hback
    have hreverse := lt_of_le_of_ne hback (fun h => hsites (τ.symm.injective h).symm)
    have hforward : σ.symm (σ i) < σ.symm (σ j) := by simpa using hij
    apply hnone
    rcases lt_or_gt_of_ne hsites with h | h
    · exact ⟨σ i, σ j, h, Or.inl ⟨hforward, hreverse⟩⟩
    · exact ⟨σ j, σ i, h, Or.inr ⟨hforward, hreverse⟩⟩
  apply hne
  refine Equiv.ext fun i => τ.symm.injective ?_
  simpa only [Function.comp_apply, id_eq, Equiv.symm_apply_apply] using
    congrFun hmono.eq_id i

/-- A comparison of any marked pair uses one real prefix for every
permutation, with one of two fixed literal terminal logs as output. -/
private theorem exists_comparison_prefixes (F : Finset (ZMod n)) (hn : 4 ≤ n) :
    ∃ plusLog minusLog : Log n, plusLog ≠ minusLog ∧
      ∀ ⦃u v : Fin (variableCount (n := n))⦄, u < v →
        ∃ w : Word, ∀ π : Equiv.Perm (Fin (variableCount (n := n))),
          (actualMul F (by omega) (wordSummary F w) (terminalWitness F hn π)).val =
            .terminal (if π.symm u < π.symm v then plusLog else minusLog) := by
  obtain ⟨baseWord, base, hpositive, hplaced⟩ := exists_named_rankFour_start F hn
  let packets (i : Fin 4) := base.block (i.val : ZMod 4)
  let baseLog := (summarize F baseWord).history
  have hlogs : baseLog ++ comparisonLog packets true ≠
      baseLog ++ comparisonLog packets false := by
    intro h
    have happend := List.append_cancel_left h
    change fusion (packets 0) (packets 1) :: _ = fusion (packets 2) (packets 3) :: _
      at happend
    have hparents := congrArg FusionRecord.left (List.cons.inj happend).1
    change base.block 0 = base.block 2 at hparents
    obtain ⟨x, hx⟩ := base.block_nonempty 0
    exact Finset.disjoint_left.mp (base.block_disjoint 0 2 (by decide)) hx (hparents ▸ hx)
  refine ⟨baseLog ++ comparisonLog packets true, baseLog ++ comparisonLog packets false,
    hlogs, ?_⟩
  intro u v huv
  obtain ⟨w, hlog, hrank, hfibre, himage⟩ :=
    exists_marked_prefix F hn baseWord base hpositive hplaced huv
  refine ⟨w, fun π => ?_⟩
  change (minimize (summarize F w)).mul (.terminal (witnessSchedule hn π).records) = _
  obtain ⟨hpath, hterminal⟩ := witnessSchedule_spec hn π
  rw [fixedWitness_product_eq F hn π (witnessSchedule hn π) hpath hterminal huv
    w hrank packets (fun i => base.block_nonempty _) hfibre himage, hlog]
  by_cases horder : π.symm u < π.symm v <;> simp [horder, baseLog]

/-- Each distinct permutation pair is separated by one actual left prefix.
The two terminal outputs are fixed before choosing the pair. -/
theorem exists_terminal_context_separation (F : Finset (ZMod n)) (hn : 4 ≤ n) :
    ∃ plus minus : ActualMinimalSummary F,
      (∃ plusLog minusLog : Log n,
        plus.val = .terminal plusLog ∧ minus.val = .terminal minusLog) ∧
      plus ≠ minus ∧
      ∀ ⦃σ τ : Equiv.Perm (Fin (variableCount (n := n)))⦄, σ ≠ τ →
        ∃ context : ActualMinimalSummary F,
          (actualMul F (by omega) context (terminalWitness F hn σ) = plus ∧
            actualMul F (by omega) context (terminalWitness F hn τ) = minus) ∨
          (actualMul F (by omega) context (terminalWitness F hn σ) = minus ∧
            actualMul F (by omega) context (terminalWitness F hn τ) = plus) := by
  obtain ⟨plusLog, minusLog, hlogs, hprefix⟩ := exists_comparison_prefixes F hn
  have hm : 2 ≤ variableCount (n := n) := by dsimp [variableCount]; omega
  let u : Fin (variableCount (n := n)) := ⟨0, by omega⟩
  let v : Fin (variableCount (n := n)) := ⟨1, by omega⟩
  have huv : u < v := by change 0 < 1; decide
  obtain ⟨w, hw⟩ := hprefix huv
  let plus := actualMul F (by omega) (wordSummary F w)
    (terminalWitness F hn (Equiv.refl _))
  let minus := actualMul F (by omega) (wordSummary F w)
    (terminalWitness F hn (Equiv.swap u v))
  have hplus : plus.val = .terminal plusLog := by
    simpa [huv] using hw (Equiv.refl _)
  have hminus : minus.val = .terminal minusLog := by
    simpa [not_lt_of_gt huv] using hw (Equiv.swap u v)
  have hne : plus ≠ minus := by
    intro h
    exact hlogs (MinimalSummary.terminal.inj (hplus.symm.trans
      ((congrArg Subtype.val h).trans hminus)))
  refine ⟨plus, minus, ⟨plusLog, minusLog, hplus, hminus⟩, hne, ?_⟩
  intro σ τ hστ
  obtain ⟨a, b, hab, horders⟩ := exists_reversed_pair hστ
  obtain ⟨contextWord, hcontext⟩ := hprefix hab
  refine ⟨wordSummary F contextWord, ?_⟩
  rcases horders with ⟨hσ, hτ⟩ | ⟨hσ, hτ⟩
  · left
    exact ⟨Subtype.ext ((by simpa only [if_pos hσ] using hcontext σ :
      _ = .terminal plusLog).trans hplus.symm),
      Subtype.ext ((by simpa only [if_neg (not_lt_of_gt hτ)] using hcontext τ :
        _ = .terminal minusLog).trans hminus.symm)⟩
  · right
    exact ⟨Subtype.ext ((by simpa only [if_neg (not_lt_of_gt hσ)] using hcontext σ :
      _ = .terminal minusLog).trans hminus.symm),
      Subtype.ext ((by simpa only [if_pos hτ] using hcontext τ :
        _ = .terminal plusLog).trans hplus.symm)⟩

/-- Separating the fixed terminal pair requires at least `(n / 2)!` distinct
factor states already on the terminal summaries. -/
theorem actual_factorial_terminal_image_bound (F : Finset (ZMod n)) (hn : 4 ≤ n) :
    ∃ plus minus : ActualMinimalSummary F,
      (∃ plusLog minusLog : Log n,
        plus.val = .terminal plusLog ∧ minus.val = .terminal minusLog) ∧
      plus ≠ minus ∧
      ∀ {Q : Type*} [Finite Q] (h : ActualMinimalSummary F → Q)
        (update : ActualMinimalSummary F → Q → Q),
        (∀ c x, h (actualMul F (by omega) c x) = update c (h x)) →
        h plus ≠ h minus →
        (n / 2).factorial ≤ Nat.card (h '' terminalSummaries F) := by
  obtain ⟨plus, minus, hterminal, hne, hcontexts⟩ :=
    exists_terminal_context_separation F hn
  refine ⟨plus, minus, hterminal, hne, ?_⟩
  intro Q _ h update hcompatible houtputs
  let action : LeftContextAction (ActualMinimalSummary F) Q (ActualMinimalSummary F) :=
    ⟨h, actualMul F (by omega), update, hcompatible⟩
  have hinj := injective_on_witnesses_of_context_separation action (terminalWitness F hn)
    (h plus) (h minus) houtputs (by
      intro σ τ hστ
      obtain ⟨c, hc⟩ := hcontexts hστ
      refine ⟨c, ?_⟩
      rcases hc with ⟨hσ, hτ⟩ | ⟨hσ, hτ⟩
      · exact Or.inl ⟨congrArg h hσ, congrArg h hτ⟩
      · exact Or.inr ⟨congrArg h hσ, congrArg h hτ⟩)
  let intoTerminalImage (π : Equiv.Perm (Fin (variableCount (n := n)))) :
      h '' terminalSummaries F :=
    ⟨h (terminalWitness F hn π), terminalWitness F hn π,
      terminalWitness_mem_terminalSummaries F hn π, rfl⟩
  have hcard := Nat.card_le_card_of_injective intoTerminalImage
    (fun _ _ eq => hinj (congrArg Subtype.val eq))
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm, variableCount] using hcard

/-- The full factor image contains its terminal restriction. -/
theorem actual_factorial_left_factor_bound (F : Finset (ZMod n)) (hn : 4 ≤ n) :
    ∃ plus minus : ActualMinimalSummary F,
      (∃ plusLog minusLog : Log n,
        plus.val = .terminal plusLog ∧ minus.val = .terminal minusLog) ∧
      plus ≠ minus ∧
      ∀ {Q : Type*} [Finite Q] (h : ActualMinimalSummary F → Q)
        (update : ActualMinimalSummary F → Q → Q),
        (∀ c x, h (actualMul F (by omega) c x) = update c (h x)) →
        h plus ≠ h minus →
        (n / 2).factorial ≤ Nat.card (Set.range h) := by
  obtain ⟨plus, minus, hterminal, hne, hbound⟩ :=
    actual_factorial_terminal_image_bound F hn
  refine ⟨plus, minus, hterminal, hne, ?_⟩
  intro Q _ h update hcompatible houtputs
  let includeImage (q : h '' terminalSummaries F) : Set.range h :=
    ⟨q.val, by
      obtain ⟨x, _, hx⟩ := q.property
      exact ⟨x, hx⟩⟩
  have hinclude : Function.Injective includeImage := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun q : Set.range h => q.val) hab
  exact (hbound h update hcompatible houtputs).trans
    (Nat.card_le_card_of_injective includeImage hinclude)

end ComposableWitnessGeometry.ActualFactorialContexts

#print axioms ComposableWitnessGeometry.ActualFactorialContexts.exists_marked_prefix
#print axioms ComposableWitnessGeometry.ActualFactorialContexts.exists_terminal_context_separation
#print axioms ComposableWitnessGeometry.ActualFactorialContexts.terminal_actualMul
#print axioms ComposableWitnessGeometry.ActualFactorialContexts.actual_factorial_terminal_image_bound
#print axioms ComposableWitnessGeometry.ActualFactorialContexts.actual_factorial_left_factor_bound
