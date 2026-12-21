import ActualGrid.ActualFactorialContexts

/-!
# Left factors from raw-letter updates

Left multiplication by a word applies the update for its last letter first.
Exact updates for `p` and `d` therefore extend by `List.foldr` to every
actual left context.
-/

namespace ComposableWitnessGeometry.LeftGeneratorFactor

open HistoryContextAlgebra RegisteredAbsorptionChains ActualFactorialContexts

variable {n : ℕ} [NeZero n]

/-- Left-letter updates act from the end of the context word towards its start. -/
def leftWordUpdate {Q : Type*} (update : Letter → Q → Q) (word : Word) (q : Q) : Q :=
  word.foldr update q

theorem wordSummary_append (F : Finset (ZMod n)) (hn : 3 ≤ n) (u v : Word) :
    actualMul F hn (wordSummary F u) (wordSummary F v) = wordSummary F (u ++ v) :=
  Subtype.ext (minimize_summarize_append F u v (by omega)).symm

theorem wordSummary_nil_mul (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (x : ActualMinimalSummary F) : actualMul F hn (wordSummary F []) x = x := by
  obtain ⟨word, hword⟩ := x.property
  have hx : wordSummary F word = x := Subtype.ext hword
  rw [← hx, wordSummary_append]
  rfl

theorem wordSummary_cons_mul (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (a : Letter) (word : Word) (x : ActualMinimalSummary F) :
    actualMul F hn (wordSummary F (a :: word)) x =
      actualMul F hn (wordSummary F [a]) (actualMul F hn (wordSummary F word) x) := by
  obtain ⟨rest, hrest⟩ := x.property
  have hx : wordSummary F rest = x := Subtype.ext hrest
  rw [← hx, wordSummary_append, wordSummary_append, wordSummary_append]
  rfl

/-- Exact left-letter updates give exact updates for every raw context word. -/
theorem leftWordUpdate_compatible (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {Q : Type*} (h : ActualMinimalSummary F → Q) (update : Letter → Q → Q)
    (compatible : ∀ a x,
      h (actualMul F hn (wordSummary F [a]) x) = update a (h x))
    (word : Word) (x : ActualMinimalSummary F) :
    h (actualMul F hn (wordSummary F word) x) = leftWordUpdate update word (h x) := by
  induction word with
  | nil => rw [wordSummary_nil_mul]; rfl
  | cons a rest ih =>
      rw [wordSummary_cons_mul, compatible, ih]
      rfl

/-- Choosing a representative word extends two exact generator updates to
deterministic updates for all actual left contexts. -/
theorem exists_left_context_updates (F : Finset (ZMod n)) (hn : 3 ≤ n)
    {Q : Type*} (h : ActualMinimalSummary F → Q) (updateP updateD : Q → Q)
    (compatibleP : ∀ x,
      h (actualMul F hn (wordSummary F [.p]) x) = updateP (h x))
    (compatibleD : ∀ x,
      h (actualMul F hn (wordSummary F [.d]) x) = updateD (h x)) :
    ∃ update : ActualMinimalSummary F → Q → Q,
      ∀ context x, h (actualMul F hn context x) = update context (h x) := by
  classical
  let letterUpdate : Letter → Q → Q
    | .p => updateP
    | .d => updateD
  have compatible a x :
      h (actualMul F hn (wordSummary F [a]) x) = letterUpdate a (h x) := by
    cases a with
    | p => exact compatibleP x
    | d => exact compatibleD x
  let representative (context : ActualMinimalSummary F) : Word :=
    Classical.choose context.property
  have represents context : wordSummary F (representative context) = context :=
    Subtype.ext (Classical.choose_spec context.property)
  refine ⟨fun context => leftWordUpdate letterUpdate (representative context), ?_⟩
  intro context x
  conv_lhs => rw [← represents context]
  exact leftWordUpdate_compatible F hn h letterUpdate compatible _ x

/-- The factorial terminal-image obstruction requires exact updates for just
the two raw left letters. -/
theorem actual_factorial_left_generator_terminal_image_bound
    (F : Finset (ZMod n)) (hn : 4 ≤ n) :
    ∃ plus minus : ActualMinimalSummary F,
      (∃ plusLog minusLog : Log n,
        plus.val = .terminal plusLog ∧ minus.val = .terminal minusLog) ∧
      plus ≠ minus ∧
      ∀ {Q : Type*} [Finite Q] (h : ActualMinimalSummary F → Q)
        (updateP updateD : Q → Q),
        (∀ x, h (actualMul F (by omega) (wordSummary F [.p]) x) = updateP (h x)) →
        (∀ x, h (actualMul F (by omega) (wordSummary F [.d]) x) = updateD (h x)) →
        h plus ≠ h minus →
        (n / 2).factorial ≤ Nat.card (h '' terminalSummaries F) := by
  obtain ⟨plus, minus, hterminal, hne, hbound⟩ :=
    actual_factorial_terminal_image_bound F hn
  refine ⟨plus, minus, hterminal, hne, ?_⟩
  intro Q _ h updateP updateD compatibleP compatibleD houtputs
  obtain ⟨update, compatible⟩ :=
    exists_left_context_updates F (by omega) h updateP updateD compatibleP compatibleD
  exact hbound h update compatible houtputs

end ComposableWitnessGeometry.LeftGeneratorFactor

#print axioms ComposableWitnessGeometry.LeftGeneratorFactor.leftWordUpdate_compatible
#print axioms ComposableWitnessGeometry.LeftGeneratorFactor.exists_left_context_updates
#print axioms ComposableWitnessGeometry.LeftGeneratorFactor.actual_factorial_left_generator_terminal_image_bound
