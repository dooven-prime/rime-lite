import Std
import Paper27.Mass
import Paper27.N7.Carrier
import Paper27.N7.FiveCell

/-!
# Paper XXVII §7: Low-Transport Lemma (Lemma 7.1, Lemma 7.2, Theorem 7.3)

Kernel-verified offset-1 heavy-comb witnesses for all 67 good moved-slot pairs
across the 30 non-identity extremal carrier contexts (\`α ≠ e\`):
- 31 good transposition pairs (complementing the 5 negative cells of §6),
  proving Lemma 7.1 (equations (7.2)–(7.3)).
- 36 good three-cycle pairs (all 3 moved directions for all 12 three-cycle
  contexts, including the Orbit-Closure witness at \`(312, 5, S, 2)\`),
  proving Lemma 7.2 (equation (7.4)).
- Theorem 7.3 (Low-Transport Lemma, equation (7.5)): for every \`c ∈ C_sel^(7)\`
  with \`c.alpha ≠ e\`, there exists \`j ∈ Mov(c.alpha)\` and a certified offset-1
  member of \`W_j(c)\`.
-/

namespace Rime.Paper27.N7

open Rime.Paper27

/-- A concrete offset-1 heavy-comb witness in \`W_j(c)\`. -/
structure OffsetOneWitness where
  param : CarrierParam
  slot : Slot3
  inc : IncomingRole
  w₁ : Word
  w₂ : Word
  deriving DecidableEq, Repr

/-- Decidable kernel check that \`W\` is a valid role-compatible, Type-II
(\`ℓ₁ ≥ 8, ℓ₁ + ℓ₂ ≤ 20\`), moved-slot tagged (\`λ(j) → α(j)\`) heavy-comb
association landing the singleton at coordinate \`1\`. -/
def OffsetOneWitness.isValid (W : OffsetOneWitness) : Bool :=
  let d := defectOfParam W.param
  let src4 := sourceState4 W.param
  let tag := lambdaCoord W.param.h W.slot
  W.param.alpha.isMoved W.slot &&
  (W.w₁.length ≥ 8) &&
  (W.w₁.length + W.w₂.length ≤ 20) &&
  match runFirstHeavyComb d W.inc W.w₁ src4 with
  | none => false
  | some st3 =>
    match runSecondHeavyComb d W.w₂ st3 with
    | none => false
    | some sOut =>
      (sOut == 1) &&
      (touchedFirst d W.inc tag W.w₁ src4 || touchedSecond d tag W.w₂ st3)

/-- The 67 certified offset-1 witnesses covering all 31 good transposition pairs
and all 36 three-cycle pairs (including the Orbit-Closure witness at \`(5, 312, S, 2)\`). -/
def goodWitnessTable : List OffsetOneWitness :=
[
  ⟨⟨.h3, .p132, .id⟩, .s3, .d1, [.d, .p, .d, .p, .p, .p, .p, .p, .d], [.p, .d, .p, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p132, .swap⟩, .s2, .d1, [.p, .d, .p, .p, .p, .p, .d, .p, .p, .p, .d], [.d, .p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p132, .swap⟩, .s3, .d2, [.p, .d, .p, .d, .p, .d, .p, .p, .d], [.p, .d, .p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p132, .id⟩, .s2, .d2, [.p, .p, .p, .p, .p, .d, .p, .p, .d], [.d, .d, .p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p132, .id⟩, .s3, .d1, [.p, .d, .p, .d, .p, .p, .p, .d], [.p, .p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p132, .id⟩, .s2, .d1, [.p, .p, .d, .d, .p, .p, .p, .d], [.p, .d, .p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p132, .id⟩, .s3, .d1, [.p, .p, .d, .p, .d, .p, .p, .d], [.p, .d, .d, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p132, .swap⟩, .s2, .d1, [.p, .d, .d, .p, .d, .p, .p, .p, .p, .d], [.p, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p132, .swap⟩, .s3, .d1, [.p, .d, .p, .d, .d, .p, .p, .d], [.p, .p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p132, .swap⟩, .s2, .d1, [.p, .p, .d, .p, .p, .p, .p, .d], [.p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p132, .swap⟩, .s3, .d1, [.p, .p, .d, .p, .p, .p, .p, .d], [.p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p213, .id⟩, .s1, .d1, [.d, .p, .d, .p, .p, .p, .p, .d], [.p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p213, .swap⟩, .s1, .d1, [.p, .p, .p, .p, .d, .p, .p, .d], [.d, .p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p213, .id⟩, .s1, .d1, [.d, .p, .p, .p, .d, .p, .p, .d], [.p, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p213, .id⟩, .s1, .d1, [.p, .d, .d, .p, .p, .d, .p, .p, .d], [.p, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p213, .id⟩, .s2, .d1, [.p, .d, .p, .p, .p, .p, .p, .d], [.p, .p, .p, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p213, .swap⟩, .s1, .d1, [.p, .d, .d, .p, .p, .p, .p, .p, .d], [.p, .d, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p213, .swap⟩, .s2, .d1, [.p, .d, .p, .p, .p, .p, .p, .d], [.d, .p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p213, .swap⟩, .s1, .d1, [.p, .d, .p, .p, .d, .p, .p, .d], [.p, .d, .d, .p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p213, .swap⟩, .s2, .d1, [.p, .d, .p, .p, .p, .p, .p, .d], [.d, .p, .p, .d, .p, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p231, .id⟩, .s1, .d2, [.p, .d, .d, .p, .d, .d, .p, .p, .p, .d], [.p, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p231, .id⟩, .s2, .d2, [.p, .p, .p, .p, .d, .p, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p231, .id⟩, .s3, .d1, [.d, .d, .p, .p, .d, .p, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p231, .swap⟩, .s1, .d2, [.p, .p, .p, .p, .d, .d, .p, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p231, .swap⟩, .s2, .d2, [.p, .p, .p, .p, .d, .d, .p, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p231, .swap⟩, .s3, .d1, [.p, .d, .d, .p, .d, .d, .p, .p, .d], [.d, .p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p231, .id⟩, .s1, .d1, [.p, .d, .d, .d, .p, .p, .p, .d], [.p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p231, .id⟩, .s2, .d1, [.p, .d, .d, .d, .p, .p, .p, .d], [.p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p231, .id⟩, .s3, .d1, [.p, .d, .d, .d, .p, .p, .p, .d], [.p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p231, .id⟩, .s1, .d2, [.d, .d, .d, .p, .d, .p, .p, .d, .p, .p, .d], [.p, .d, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p231, .id⟩, .s2, .d1, [.d, .d, .d, .p, .d, .p, .d, .p, .p, .d], [.p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p231, .id⟩, .s3, .d1, [.d, .d, .d, .p, .d, .p, .d, .p, .p, .d], [.p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p231, .swap⟩, .s1, .d2, [.p, .d, .d, .d, .d, .p, .p, .p, .d], [.p, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p231, .swap⟩, .s2, .d2, [.d, .p, .p, .p, .p, .p, .p, .d], [.p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p231, .swap⟩, .s3, .d2, [.d, .p, .p, .p, .p, .p, .p, .d], [.p, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p231, .swap⟩, .s1, .d2, [.d, .p, .p, .d, .d, .p, .p, .d], [.p, .p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p231, .swap⟩, .s2, .d2, [.d, .p, .p, .d, .d, .p, .p, .d], [.p, .p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p231, .swap⟩, .s3, .d2, [.d, .p, .p, .d, .d, .p, .p, .d], [.p, .p, .d, .p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p312, .id⟩, .s1, .d1, [.d, .p, .d, .p, .d, .p, .p, .d], [.d, .p, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p312, .id⟩, .s2, .d2, [.d, .p, .p, .p, .p, .p, .p, .d], [.p, .p, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p312, .id⟩, .s3, .d1, [.p, .p, .d, .d, .d, .p, .p, .p, .p, .d], [.p, .d, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p312, .swap⟩, .s1, .d1, [.p, .p, .p, .p, .d, .d, .p, .p, .d], [.p, .d, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p312, .swap⟩, .s2, .d2, [.d, .p, .p, .p, .p, .p, .p, .d], [.p, .p, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p312, .swap⟩, .s3, .d1, [.p, .p, .d, .p, .p, .p, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p312, .id⟩, .s1, .d1, [.p, .d, .d, .d, .p, .d, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p312, .id⟩, .s2, .d2, [.d, .p, .p, .p, .d, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p312, .id⟩, .s3, .d2, [.d, .p, .p, .p, .d, .p, .p, .d], [.p, .d, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p312, .id⟩, .s1, .d2, [.d, .p, .p, .p, .d, .d, .p, .p, .d], [.p, .p, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p312, .id⟩, .s2, .d1, [.p, .d, .p, .d, .d, .p, .p, .p, .p, .d], [.p, .p, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p312, .id⟩, .s3, .d2, [.p, .d, .d, .p, .d, .p, .p, .p, .p, .p, .d], [.p, .d, .p, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p312, .swap⟩, .s1, .d2, [.d, .d, .p, .d, .d, .p, .p, .d], [.p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p312, .swap⟩, .s2, .d2, [.d, .d, .p, .d, .d, .p, .p, .d], [.p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h4, .p312, .swap⟩, .s3, .d2, [.d, .d, .p, .d, .d, .p, .p, .d], [.p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p312, .swap⟩, .s1, .d2, [.p, .d, .d, .p, .d, .p, .d, .d, .p, .p, .d], [.p, .d, .p, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p312, .swap⟩, .s2, .d1, [.p, .d, .d, .d, .d, .p, .p, .p, .p, .p, .d], [.p, .p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p312, .swap⟩, .s3, .d1, [.p, .d, .d, .d, .d, .p, .p, .p, .p, .p, .d], [.p, .p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p321, .id⟩, .s1, .d2, [.p, .p, .p, .p, .d, .p, .p, .p, .d], [.d, .p, .d, .p, .d, .p, .p, .d]⟩,
  ⟨⟨.h3, .p321, .swap⟩, .s1, .d2, [.d, .p, .d, .p, .d, .p, .p, .d], [.p, .d, .d, .p, .p, .p, .d, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h3, .p321, .swap⟩, .s3, .d1, [.d, .p, .d, .p, .d, .p, .p, .p, .d, .p, .d, .p, .p, .d], [.p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p321, .id⟩, .s1, .d2, [.p, .d, .d, .p, .d, .p, .p, .d], [.d, .p, .d, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p321, .id⟩, .s3, .d2, [.p, .d, .d, .p, .d, .p, .p, .d], [.d, .p, .d, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p321, .id⟩, .s1, .d2, [.d, .p, .p, .p, .d, .p, .p, .d], [.p, .d, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h5, .p321, .id⟩, .s3, .d2, [.d, .p, .p, .p, .d, .p, .p, .d], [.p, .d, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p321, .swap⟩, .s1, .d1, [.p, .d, .p, .p, .d, .p, .d, .p, .p, .p, .d], [.p, .d, .p, .p, .p, .d]⟩,
  ⟨⟨.h4, .p321, .swap⟩, .s3, .d2, [.p, .d, .d, .d, .p, .d, .p, .p, .d], [.d, .p, .d, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p321, .swap⟩, .s1, .d2, [.p, .p, .p, .p, .d, .p, .d, .d, .p, .p, .p, .d], [.p, .d, .d, .p, .p, .d]⟩,
  ⟨⟨.h5, .p321, .swap⟩, .s3, .d2, [.d, .p, .p, .p, .p, .d, .p, .p, .p, .d], [.d, .p, .d, .p, .p, .p, .p, .d]⟩
]

/-- The 5 menu-bad pairs \`B\` from equation (6.2) / Lemma 7.1 (7.2). -/
def isBadPair (c : CarrierParam) (j : Slot3) : Bool :=
  (c == negParam_132_2_3I && j == .s2) ||
  (c == negParam_213_2_3I && j == .s2) ||
  (c == negParam_213_2_3S && j == .s2) ||
  (c == negParam_213_2_4I && j == .s2) ||
  (c == negParam_321_3_3I && j == .s3)

/-- Lookup a certified witness for \`(c, j)\` in \`goodWitnessTable\`. -/
def findWitness (c : CarrierParam) (j : Slot3) : Option OffsetOneWitness :=
  goodWitnessTable.find? (fun W => W.param == c && W.slot == j)

/-- All 67 witnesses in \`goodWitnessTable\` are kernel-verified valid offset-1 heavy combs. -/
theorem all_67_witnesses_valid :
    goodWitnessTable.length = 67 ∧
    goodWitnessTable.all OffsetOneWitness.isValid = true := by
  exact ⟨rfl, rfl⟩

/-- Lemma 7.1 (transposition landing, equations (7.2)–(7.3)):
1. For every transposition context \`c\` and moved slot \`j ∈ Mov(c.alpha)\`,
   \`(c, j)\` has a certified offset-1 witness in \`goodWitnessTable\` iff \`¬ isBadPair c j\`
   (the 5 bad pairs are exactly those eliminated by Corollary 6.5).
2. Every transposition context has at least one good moved direction \`j ∈ Mov(c.alpha)\`
   with a certified offset-1 heavy comb. -/
theorem lemma_7_1_transposition_landing :
    allSelected.all (fun c =>
      if !c.alpha.isTransposition then true
      else
        allSlots3.all (fun j =>
          if !c.alpha.isMoved j then true
          else decide ((findWitness c j).isSome = !isBadPair c j)) &&
        allSlots3.any (fun j =>
          c.alpha.isMoved j && (findWitness c j).isSome)) = true := by
  rfl

/-- Lemma 7.2 (three-cycle landing, equation (7.4)):
for every three-cycle context \`c\` (\`α ∈ (231, 312)\`) and every slot \`j ∈ (1, 2, 3)\`,
there is a certified offset-1 heavy comb in \`goodWitnessTable\`. -/
theorem lemma_7_2_three_cycle_landing :
    allSelected.all (fun c =>
      if !c.alpha.isThreeCycle then true
      else allSlots3.all (fun j => (findWitness c j).isSome)) = true := by
  rfl

/-- Theorem 7.3 (Low-Transport Lemma, equation (7.5)):
for every non-predecessor extremal carrier context \`c ∈ C_sel^(7)\` with \`c.alpha ≠ e\`,
there exists \`j ∈ Mov(c.alpha)\` and a certified valid offset-1 heavy-comb witness \`W\`
in \`W_j(c)\`. -/
theorem theorem_7_3_low_transport :
    ∀ c ∈ allSelected, c.alpha ≠ .p123 →
      ∃ j : Slot3, ∃ W : OffsetOneWitness,
        W.param = c ∧ W.slot = j ∧ c.alpha.isMoved j = true ∧ W.isValid = true := by
  have hall :
      allSelected.all (fun c =>
        if c.alpha == .p123 then true
        else allSlots3.any (fun j =>
          match findWitness c j with
          | none => false
          | some W => W.param == c && W.slot == j && c.alpha.isMoved j && W.isValid)) = true := by
    rfl
  intro c hc hne
  have h1 := List.all_eq_true.1 hall c hc
  have hne' : (c.alpha == .p123) = false := beq_false_of_ne hne
  rw [hne'] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h1
  obtain ⟨j, _, hj⟩ := h1
  cases hfind : findWitness c j with
  | none => rw [hfind] at hj; cases hj
  | some W =>
    rw [hfind] at hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    exact ⟨j, W, hj.1.1.1, hj.1.1.2, hj.1.2, hj.2⟩

end Rime.Paper27.N7
