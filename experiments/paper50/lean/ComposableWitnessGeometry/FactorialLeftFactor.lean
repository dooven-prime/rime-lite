import Mathlib

/-!
# Finite factors detected by left contexts

This module isolates the finite-state argument used by the factorial
left-action obstruction. A family of witnesses remains injective in any
factor that supports deterministic updates by all left contexts, provided
each pair of distinct witnesses can be sent to two fixed, distinct outputs
by some context.

Constructing those contexts from circular fusion histories is a separate
model-specific theorem.
-/

namespace ComposableWitnessGeometry.FactorialLeftFactor

/-- A context acts on source summaries and on factor states, compatibly with
the observation map. -/
structure LeftContextAction (X Q C : Type*) where
  observe : X → Q
  sourceAct : C → X → X
  factorAct : C → Q → Q
  compatible : ∀ c x, observe (sourceAct c x) = factorAct c (observe x)

/-- If every pair of distinct witnesses has a left context that sends their
observations to two fixed distinct states, then the observation map is
injective on the witness family. -/
theorem injective_on_witnesses_of_context_separation
    {W X Q C : Type*}
    (action : LeftContextAction X Q C)
    (witness : W → X) (plus minus : Q)
    (houtputs : plus ≠ minus)
    (hseparates : ∀ ⦃a b : W⦄, a ≠ b →
      ∃ c, (action.observe (action.sourceAct c (witness a)) = plus ∧
            action.observe (action.sourceAct c (witness b)) = minus) ∨
           (action.observe (action.sourceAct c (witness a)) = minus ∧
            action.observe (action.sourceAct c (witness b)) = plus)) :
    Function.Injective (action.observe ∘ witness) := by
  intro a b hab
  change action.observe (witness a) = action.observe (witness b) at hab
  by_contra hne
  obtain ⟨c, hcase⟩ := hseparates hne
  have hafter :
      action.observe (action.sourceAct c (witness a)) =
        action.observe (action.sourceAct c (witness b)) := by
    calc
      action.observe (action.sourceAct c (witness a)) =
          action.factorAct c (action.observe (witness a)) :=
        action.compatible c (witness a)
      _ = action.factorAct c (action.observe (witness b)) := congrArg _ hab
      _ = action.observe (action.sourceAct c (witness b)) :=
        (action.compatible c (witness b)).symm
  rcases hcase with hcase | hcase
  · exact houtputs (hcase.1.symm.trans (hafter.trans hcase.2))
  · exact houtputs (hcase.2.symm.trans (hafter.symm.trans hcase.1))

/-- The image of a finite witness family has at least as many states as the
family when distinct witnesses are separated by left contexts. -/
theorem card_image_ge_of_context_separation
    {W X Q C : Type*} [Fintype W] [DecidableEq Q]
    (action : LeftContextAction X Q C)
    (witness : W → X) (plus minus : Q)
    (houtputs : plus ≠ minus)
    (hseparates : ∀ ⦃a b : W⦄, a ≠ b →
      ∃ c, (action.observe (action.sourceAct c (witness a)) = plus ∧
            action.observe (action.sourceAct c (witness b)) = minus) ∨
           (action.observe (action.sourceAct c (witness a)) = minus ∧
            action.observe (action.sourceAct c (witness b)) = plus)) :
    Fintype.card W ≤ (Finset.univ.image (action.observe ∘ witness)).card := by
  let observed := action.observe ∘ witness
  have hinj : Function.Injective observed :=
    injective_on_witnesses_of_context_separation action witness plus minus
      houtputs hseparates
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Permutation-indexed witnesses have factorially many distinct factor
states once the pairwise context-separation property is supplied. -/
theorem factorial_le_factor_image_of_context_separation
    {m : ℕ} {X Q C : Type*} [DecidableEq Q]
    (action : LeftContextAction X Q C)
    (witness : Equiv.Perm (Fin m) → X) (plus minus : Q)
    (houtputs : plus ≠ minus)
    (hseparates : ∀ ⦃σ τ : Equiv.Perm (Fin m)⦄, σ ≠ τ →
      ∃ c, (action.observe (action.sourceAct c (witness σ)) = plus ∧
            action.observe (action.sourceAct c (witness τ)) = minus) ∨
           (action.observe (action.sourceAct c (witness σ)) = minus ∧
            action.observe (action.sourceAct c (witness τ)) = plus)) :
    m.factorial ≤
      (Finset.univ.image (action.observe ∘ witness)).card := by
  have hcard := card_image_ge_of_context_separation action witness plus minus
    houtputs hseparates
  simpa only [Fintype.card_perm, Fintype.card_fin] using hcard

/-- The full finite factor has at least as many states as the permutation
witness family when the same context-separation property holds. -/
theorem factorial_le_full_factor_image_card_of_context_separation
    {m : ℕ} {X Q C : Type*} [Fintype X] [DecidableEq Q]
    (action : LeftContextAction X Q C)
    (witness : Equiv.Perm (Fin m) → X) (plus minus : Q)
    (houtputs : plus ≠ minus)
    (hseparates : ∀ ⦃σ τ : Equiv.Perm (Fin m)⦄, σ ≠ τ →
      ∃ c, (action.observe (action.sourceAct c (witness σ)) = plus ∧
            action.observe (action.sourceAct c (witness τ)) = minus) ∨
           (action.observe (action.sourceAct c (witness σ)) = minus ∧
            action.observe (action.sourceAct c (witness τ)) = plus)) :
    m.factorial ≤ (Finset.univ.image action.observe).card := by
  have hwitness := factorial_le_factor_image_of_context_separation
    action witness plus minus houtputs hseparates
  have himage :
      Finset.univ.image (action.observe ∘ witness) ⊆
        Finset.univ.image action.observe := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨σ, -, rfl⟩
    exact Finset.mem_image.mpr ⟨witness σ, Finset.mem_univ _, rfl⟩
  exact hwitness.trans (Finset.card_le_card himage)

#print axioms injective_on_witnesses_of_context_separation
#print axioms card_image_ge_of_context_separation
#print axioms factorial_le_factor_image_of_context_separation
#print axioms factorial_le_full_factor_image_card_of_context_separation

end ComposableWitnessGeometry.FactorialLeftFactor
