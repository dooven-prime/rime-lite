import ActualComparisonGrid
import FusionLogSchedule.CanonicalRealization
import WitnessGeometry.NearOrthogonalCode
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.NatCard

/-! A graded-signature realization of the frozen XLVIII minimal quotient. -/

namespace WitnessGeometry.ActualRankBudget

open RegisteredAbsorptionChains FusionLogReplay FusionLogSchedule HistoryContextAlgebra
open ActualComparisonGrid NearOrthogonalCode
open scoped BigOperators

noncomputable section

variable {n : ℕ} [NeZero n]

/-- The complete effective log survives the rank-one phase quotient. -/
def history {F : Finset (ZMod n)} (x : ActualMinimalSummary F) : Log n :=
  match x.val with
  | .placed a => a.history
  | .terminal log => log

@[simp] theorem history_actualWord (F : Finset (ZMod n)) (w : Word) :
    history (actualWord F w) = (summarize F w).history := by
  classical
  by_cases h : IsConstant (summarize F w).position <;>
    simp [history, actualWord, minimize, h]

/-- The right action is the published chronological summary product. -/
def rightWord {F : Finset (ZMod n)} (hn : 2 ≤ n)
    (x : ActualMinimalSummary F) (v : Word) : ActualMinimalSummary F :=
  ⟨x.val.mul (actualWord F v).val, by
    obtain ⟨u, hu⟩ := x.property
    exact ⟨u ++ v, by rw [minimize_summarize_append F u v hn, hu]; rfl⟩⟩

@[simp] theorem rightWord_actualWord (F : Finset (ZMod n)) (hn : 2 ≤ n) (u v : Word) :
    rightWord hn (actualWord F u) v = actualWord F (u ++ v) :=
  Subtype.ext (minimize_summarize_append F u v hn).symm

private theorem inductionOnWord {F : Finset (ZMod n)} (x : ActualMinimalSummary F)
    {P : ActualMinimalSummary F → Prop} (h : ∀ w, P (actualWord F w)) : P x := by
  obtain ⟨w, hw⟩ := x.property
  rw [← show actualWord F w = x from Subtype.ext hw]
  exact h w

def occupiedSitesOfMap (f : ZMod n → ZMod n) : Finset (ZMod n) :=
  Finset.univ.image f

private theorem placed_at_of_map (f : ZMod n → ZMod n) (q : ZMod n) :
    q ∈ occupiedSitesOfMap f ↔ placementOfMap f q ≠ none := by
  simp only [ne_eq, placementOfMap_none_iff, ← Finset.nonempty_iff_ne_empty]
  simp [occupiedSitesOfMap, sourceFiber, Finset.Nonempty]

private theorem offsets_strict {r : ℕ} [NeZero r]
    (a : LegalNamedPlacement n r (ZMod n)) (ha : a.PositivelyOrdered) :
    StrictMono (fun i : Fin r => (a.position (i.val : ZMod r) - a.position 0).val) := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have h0 : i.val < r + 1 := i.castSucc.isLt
      have h1 : i.val + 1 < r + 1 := i.succ.isLt
      change (a.position (i.val : ZMod (r + 1)) - a.position 0).val <
        (a.position ((i.val + 1 : ℕ) : ZMod (r + 1)) - a.position 0).val
      simpa only [LegalNamedPlacement.offset, if_pos h0, if_pos h1]
        using ha i.val h0

private theorem offsets_range {r : ℕ} [NeZero r] (a : LegalNamedPlacement n r (ZMod n)) :
    Set.range (fun i : Fin r => (a.position (i.val : ZMod r) - a.position 0).val) =
      (fun q : ZMod n => (q - a.position 0).val) '' {q | a.placed q ≠ none} := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, by change a.placed (a.position _) ≠ none; simp [a.placed_at], rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi⟩ := a.only_named q hq
    refine ⟨⟨i.val, i.val_lt⟩, ?_⟩
    simpa only [ZMod.natCast_zmod_val] using
      congrArg (fun p : ZMod n => (p - a.position 0).val) hi

private theorem sourceOrdered_map_eq {f g : ZMod n → ZMod n}
    (hf : SourceOrdered (placementOfMap f)) (hg : SourceOrdered (placementOfMap g))
    (hblocks : placedBlocks (placementOfMap f) = placedBlocks (placementOfMap g))
    (hsites : occupiedSitesOfMap f = occupiedSitesOfMap g) (hanchor : f 0 = g 0) : f = g := by
  let P := placementOfMap f
  let Q := placementOfMap g
  let r := (placedBlocks P).card
  have : NeZero r := ⟨(sourceOrdered_blocks_card_pos P hf).ne'⟩
  let a := canonicalLegalNamed P P hf hf rfl
  let b := canonicalLegalNamed P Q hf hg hblocks
  have hname : a.block = b.block := by
    funext i
    rw [canonicalLegalNamed_block, canonicalLegalNamed_block]
  have hzero : (0 : ZMod n) ∈ a.block 0 := by
    dsimp [a]
    rw [canonicalLegalNamed_block]
    have hpos : 0 < r := NeZero.pos r
    rw [show (ZMod.finEquiv r).symm (0 : ZMod r) = (⟨0, hpos⟩ : Fin r) by
      simpa only [Nat.cast_zero] using finEquiv_symm_natCast 0 hpos]
    exact canonicalBlock_zero_mem P hf
  have hf_at (i : ZMod r) (c : ZMod n) (hc : c ∈ a.block i) : f c = a.position i := by
    have hp : P (a.position i) = some (a.block i) := a.placed_at i
    exact (mem_sourceFiber f c _).mp ((placementOfMap_some_iff f _ _).mp hp |>.1.symm ▸ hc)
  have hg_at (i : ZMod r) (c : ZMod n) (hc : c ∈ a.block i) : g c = b.position i := by
    have hp : Q (b.position i) = some (a.block i) := by rw [hname]; exact b.placed_at i
    exact (mem_sourceFiber g c _).mp ((placementOfMap_some_iff g _ _).mp hp |>.1.symm ▸ hc)
  have hbase : a.position 0 = b.position 0 :=
    (hf_at 0 0 hzero).symm.trans (hanchor.trans (hg_at 0 0 hzero))
  have hoccupied : {q | a.placed q ≠ none} = {q | b.placed q ≠ none} := by
    ext q
    change P q ≠ none ↔ Q q ≠ none
    rw [← placed_at_of_map, ← placed_at_of_map, hsites]
  have hoffsets :=
    ((offsets_strict a (canonicalLegalNamed_positive P P hf hf rfl)).range_inj
      (offsets_strict b (canonicalLegalNamed_positive P Q hf hg hblocks))).mp
      (by rw [offsets_range, offsets_range, hoccupied, hbase])
  funext c
  obtain ⟨i, hi⟩ := a.atom_covered c
  rw [hf_at i c hi, hg_at i c hi]
  have h := congrFun hoffsets (⟨i.val, i.val_lt⟩ : Fin r)
  simp only [ZMod.natCast_zmod_val, hbase] at h
  exact sub_left_inj.mp (ZMod.val_injective n h)

theorem position_eq_of_history_and_signature (F : Finset (ZMod n)) (hn : 3 ≤ n) (u v : Word)
    (hh : (summarize F u).history = (summarize F v).history)
    (hs : occupiedSitesOfMap (summarize F u).position =
      occupiedSitesOfMap (summarize F v).position)
    (hb : (summarize F u).position 0 = (summarize F v).position 0) :
    (summarize F u).position = (summarize F v).position := by
  have ho (w : Word) := run_ordered F (singletonExecution n) w (by omega)
    singletonExecution_ordered
  have hP (w : Word) := summarize_placed F w (by omega)
  have hu := actual_trace_admissible F (singletonExecution n) u hn singletonExecution_ordered
  have hv := actual_trace_admissible F (singletonExecution n) v hn singletonExecution_ordered
  change eventTrace F (singletonExecution n) u = eventTrace F (singletonExecution n) v at hh
  rw [hh] at hu
  have hp := hu.last_unique hv
  rw [packetSet_eq_placedBlocks _ (ho u), packetSet_eq_placedBlocks _ (ho v), hP, hP] at hp
  exact sourceOrdered_map_eq (hP u ▸ ho u) (hP v ▸ ho v) hp hs hb

/-- The occupied sites and the physical site of atom zero, with a single
absorbing value for terminal summaries. -/
abbrev Signature (n : ℕ) := Option (Finset (ZMod n) × ZMod n)

def signature {F : Finset (ZMod n)} (x : ActualMinimalSummary F) : Signature n :=
  match x.val with
  | .placed a => some (occupiedSitesOfMap a.position, a.position 0)
  | .terminal _ => none

def nextSignature : Signature n → Letter → Signature n
  | none, _ => none
  | some (sites, anchor), a =>
      let stepMap := wordMap (n := n) [a]
      let nextSites := sites.image stepMap
      if nextSites.card = 1 then none else some (nextSites, stepMap anchor)

private theorem signature_actualWord (F : Finset (ZMod n)) (w : Word) :
    signature (actualWord F w) =
      if (occupiedSitesOfMap (summarize F w).position).card = 1 then none
      else some (occupiedSitesOfMap (summarize F w).position, (summarize F w).position 0) := by
  classical
  by_cases h : IsConstant (summarize F w).position
  · have hcard := (isConstant_iff_rank_one _).mp h
    simp [signature, actualWord, minimize, h, occupiedSitesOfMap, hcard]
  · have hcard := mt (isConstant_iff_rank_one _).mpr h
    simp [signature, actualWord, minimize, h, occupiedSitesOfMap, hcard]

private theorem signature_rightLetter {F : Finset (ZMod n)} (hn : 2 ≤ n)
    (x : ActualMinimalSummary F) (a : Letter) :
    signature (rightWord hn x [a]) = nextSignature (signature x) a := by
  induction x using inductionOnWord with
  | h w =>
      rw [rightWord_actualWord, signature_actualWord, signature_actualWord]
      have hp : (summarize F (w ++ [a])).position =
          wordMap [a] ∘ (summarize F w).position := wordMap_append w [a]
      have hi : occupiedSitesOfMap (summarize F (w ++ [a])).position =
          (occupiedSitesOfMap (summarize F w).position).image (wordMap [a]) := by
        rw [hp, occupiedSitesOfMap, occupiedSitesOfMap, Finset.image_image]
      by_cases h : (occupiedSitesOfMap (summarize F w).position).card = 1
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
        simp [hi, hq, nextSignature]
      · rw [hi]
        simp [h, hp, nextSignature]

private theorem history_signature_injective (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    Function.Injective (fun x : ActualMinimalSummary F => (history x, signature x)) := by
  intro x y
  induction x using inductionOnWord with
  | h u =>
    induction y using inductionOnWord with
    | h v =>
      intro h
      have hh := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      simp only [history_actualWord, signature_actualWord] at hh hs
      classical
      apply Subtype.ext
      apply (minimize_eq_iff _ _).mpr
      refine ⟨hh, ?_⟩
      split at hs <;> split at hs
      · exact Or.inr ⟨(isConstant_iff_rank_one _).mpr ‹_›, (isConstant_iff_rank_one _).mpr ‹_›⟩
      · cases hs
      · cases hs
      · rcases Option.some.inj hs with hs
        exact Or.inl (position_eq_of_history_and_signature F hn u v hh
          (congrArg Prod.fst hs) (congrArg Prod.snd hs))

def level {F : Finset (ZMod n)} (x : ActualMinimalSummary F) : ℕ :=
  match x.val with
  | .placed a => summaryRank a
  | .terminal _ => 1

private theorem level_actualWord (F : Finset (ZMod n)) (w : Word) :
    level (actualWord F w) = summaryRank (summarize F w) := by
  classical
  by_cases h : IsConstant (summarize F w).position
  · simpa [actualWord, level, minimize, h, summaryRank] using
      ((isConstant_iff_rank_one _).mp h).symm
  · simp [actualWord, level, minimize, h]

theorem level_add_length (F : Finset (ZMod n)) (hn : 3 ≤ n) (x : ActualMinimalSummary F) :
    (history x).length + level x = n := by
  induction x using inductionOnWord with
  | h w => simpa only [history_actualWord, level_actualWord] using actual_summary_rank_add_length F w hn

abbrev ActualLogs (F : Finset (ZMod n)) := Set.range (history (F := F))

def gradedSystem (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    RankBudgetEmbedding.GradedSystem (State := ActualMinimalSummary F) (Label := ActualLogs F)
      (Signature := Signature n) (Letter := Letter) where
  height := n
  level := level
  label x := ⟨history x, x, rfl⟩
  signature := signature
  step x a := rightWord (by omega) x [a]
  nextSignature := nextSignature
  height_pos := by omega
  level_pos x := by
    induction x using inductionOnWord with
    | h w => rw [level_actualWord]; exact summaryRank_pos _
  level_le_height x := by have := level_add_length F hn x; omega
  step_level_le x a := by
    induction x using inductionOnWord with
    | h w =>
      rw [rightWord_actualWord]
      have h := level_add_length F hn (actualWord F (w ++ [a]))
      have h' := level_add_length F hn (actualWord F w)
      simp only [history_actualWord, summarize, eventTrace_append, List.length_append] at h h'
      omega
  label_of_level_eq x a h := by
    induction x using inductionOnWord with
    | h w =>
      rw [rightWord_actualWord] at h ⊢
      have h' := level_add_length F hn (actualWord F (w ++ [a]))
      have h'' := level_add_length F hn (actualWord F w)
      simp only [history_actualWord, summarize, eventTrace_append, List.length_append] at h' h''
      have hzero : (eventTrace F (run F (singletonExecution n) w) [a]).length = 0 := by omega
      apply Subtype.ext
      simp only [history_actualWord, summarize, eventTrace_append, List.length_eq_zero_iff.mp hzero,
        List.append_nil]
  signature_step x a := signature_rightLetter (by omega) x a
  label_signature_injective := by
    intro x y h
    have hs : signature x = signature y := congrArg Prod.snd h
    exact history_signature_injective F hn
      (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) hs)

def quotientCard (F : Finset (ZMod n)) : ℕ :=
  Nat.card (ActualMinimalSummary F)

theorem quotientCard_formula (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    quotientCard F = n.factorial + ∑ s : VisibleRank n,
      (n.factorial / s.val.factorial) * (s.val * Nat.choose n s.val) := by
  rw [quotientCard, ← Nat.card_congr (contextQuotientEquivActualMinimal F hn)]
  exact card_logContextQuotient F hn

theorem factorial_le_quotientCard (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    n.factorial ≤ quotientCard F := by rw [quotientCard_formula F hn]; omega

theorem actualFinite (F : Finset (ZMod n)) (hn : 3 ≤ n) : Finite (ActualMinimalSummary F) :=
  (Nat.card_pos_iff.mp ((Nat.factorial_pos n).trans_le (factorial_le_quotientCard F hn))).2

theorem quotientCard_le (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    quotientCard F ≤ n.factorial * (1 + n * 2 ^ n) := by
  classical
  have hs : (∑ s : VisibleRank n, Nat.choose n s.val) ≤ 2 ^ n := by
    have ht : (Finset.Icc 2 n : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro i hi
      have := (Finset.mem_Icc.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    change (∑ s ∈ (Finset.Icc 2 n).attach, Nat.choose n s.val) ≤ 2 ^ n
    rw [Finset.sum_attach]
    rw [← Nat.sum_range_choose]
    exact Finset.sum_le_sum_of_subset ht
  rw [quotientCard_formula F hn, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ s : VisibleRank n, (n.factorial * n) * Nat.choose n s.val := by
      apply Finset.sum_le_sum
      intro s _
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.div_le_self _ _)
        (Nat.mul_le_mul_right _ (Finset.mem_Icc.mp s.property).2)
    _ = (n.factorial * n) * ∑ s : VisibleRank n, Nat.choose n s.val := by
      rw [Finset.mul_sum]
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hs

/-- A binary label budget of order `n log n`, from the finite quotient count. -/
def bitBudget (n : ℕ) : ℕ := (n + 1) * (Nat.clog 2 n + 1)

theorem quotientCard_le_bitBudget (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    quotientCard F ≤ 2 ^ bitBudget n := by
  have hp : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hbase : 1 ≤ n * 2 ^ n := by
    have : 0 < n * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
    omega
  calc
    quotientCard F ≤ n.factorial * (1 + n * 2 ^ n) := quotientCard_le F hn
    _ ≤ n ^ n * (2 * (n * 2 ^ n)) :=
      Nat.mul_le_mul n.factorial_le_pow (by omega)
    _ ≤ (2 ^ Nat.clog 2 n) ^ n * (2 * (2 ^ Nat.clog 2 n * 2 ^ n)) := by
      gcongr
    _ = 2 ^ bitBudget n := by
      have htwo (k : ℕ) : 2 * 2 ^ k = 2 ^ (k + 1) := by
        rw [pow_succ, Nat.mul_comm]
      rw [bitBudget, ← pow_mul, ← pow_add, htwo, ← pow_add]
      congr 1
      ring

theorem signature_card : Fintype.card (Signature n) = 1 + n * 2 ^ n := by
  simp [Signature, Fintype.card_finset, Nat.add_comm, Nat.mul_comm]

def defect (s : ℝ) : ℝ := 1 - s ^ 2 / 2

/-- Number of coordinates used by the actual graded-signature code. -/
def embeddingDimension (n : ℕ) (s : ℝ) : ℕ :=
  (1 + n * 2 ^ n) * (1 + ⌈32 * (n : ℝ) ^ 2 * (bitBudget n + 1) / (defect s) ^ 2⌉₊)

/-- The actual subcritical upper bound at the code points. -/
theorem exists_actual_rank_budget (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (s : ℝ) (hs : 0 < s) (hsq : s ^ 2 < 2) :
    ∃ E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin (embeddingDimension n s)),
      (∀ x, ‖E x‖ ≤ 1) ∧
      (∀ x y, x ≠ y → s ≤ dist (E x) (E y)) ∧
      ActualGrid.RightNonexpansive F E := by
  classical
  have := actualFinite F hn
  have : Finite (ActualLogs F) :=
    Finite.of_surjective (fun x => (⟨history x, x, rfl⟩ : ActualLogs F))
      (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  let := Fintype.ofFinite (ActualLogs F)
  have hcard : Fintype.card (ActualLogs F) ≤ 2 ^ bitBudget n := by
    rw [← Nat.card_eq_fintype_card]
    exact (Finite.card_range_le _).trans (quotientCard_le_bitBudget F hn)
  let G := gradedSystem F hn
  have hdim : gradedEmbeddingDimension (Fintype.card (Signature n)) (bitBudget n) G.height s =
      embeddingDimension n s := by
    rw [gradedEmbeddingDimension, signature_card, embeddingDimension]
    rfl
  rw [← hdim]
  obtain ⟨E, hb, hg, hw⟩ := exists_graded_signature_realization
    (bitBudget n) (binaryMessageEmbeddingOfCard (bitBudget n) hcard)
    (binaryMessageEmbeddingOfCard_injective (bitBudget n) hcard) s hs hsq G
  refine ⟨E, hb, hg, ?_⟩
  intro u v a
  have h := hw [a] (actualWord F u) (actualWord F v)
  change dist (E (rightWord (by omega) (actualWord F u) [a]))
    (E (rightWord (by omega) (actualWord F v) [a])) ≤ _ at h
  simpa only [rightWord_actualWord] using h

#print axioms position_eq_of_history_and_signature
#print axioms gradedSystem
#print axioms quotientCard_le_bitBudget
#print axioms exists_actual_rank_budget

end

end WitnessGeometry.ActualRankBudget
