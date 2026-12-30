import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Paper XXVI v2.0: pair distance and a decreasing letter

A complete deterministic automaton on `Fin n` with alphabet `Fin k`.
If a pair has a finite merging word of minimal length `j ≥ 1`, then some
letter sends that pair to a pair whose merging distance is `j - 1`, or
absorbs it when `j = 1`.
-/

namespace Rime.Paper26

structure FiniteAutomaton (n k : ℕ) where
  step : Fin k → Fin n → Fin n

def actWord {n k : ℕ} (A : FiniteAutomaton n k) (w : List (Fin k)) (x : Fin n) : Fin n :=
  w.foldl (fun y a => A.step a y) x

theorem actWord_cons {n k : ℕ} (A : FiniteAutomaton n k) (a : Fin k)
    (w : List (Fin k)) (x : Fin n) :
    actWord A (a :: w) x = actWord A w (A.step a x) :=
  rfl

def MergesIn {n k : ℕ} (A : FiniteAutomaton n k) (x y : Fin n) (t : ℕ) : Prop :=
  ∃ w : List (Fin k), w.length = t ∧ actWord A w x = actWord A w y

def MinimalMergeLength {n k : ℕ} (A : FiniteAutomaton n k) (x y : Fin n) (j : ℕ) : Prop :=
  MergesIn A x y j ∧ ∀ t, t < j → ¬ MergesIn A x y t

theorem exists_decreasing_letter {n k : ℕ} (A : FiniteAutomaton n k)
    {x y : Fin n} {j : ℕ} (hj : 1 ≤ j) (hmin : MinimalMergeLength A x y j) :
    ∃ a : Fin k,
      (j = 1 ∧ A.step a x = A.step a y) ∨
        (2 ≤ j ∧ MinimalMergeLength A (A.step a x) (A.step a y) (j - 1)) := by
  rcases hmin.1 with ⟨w, hwlen, hwmerge⟩
  cases w with
  | nil =>
      simp at hwlen
      omega
  | cons a w =>
      have hwlen' : w.length = j - 1 := by
        simp at hwlen
        omega
      refine ⟨a, ?_⟩
      by_cases hj1 : j = 1
      · left
        refine ⟨hj1, ?_⟩
        have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simpa [actWord] using hwmerge
      · right
        have hj2 : 2 ≤ j := by omega
        refine ⟨hj2, ?_⟩
        constructor
        · refine ⟨w, hwlen', ?_⟩
          simpa [actWord_cons] using hwmerge
        · intro t ht hmerge
          rcases hmerge with ⟨u, hulen, humerge⟩
          have : MergesIn A x y (t + 1) := by
            refine ⟨a :: u, by simp [hulen], ?_⟩
            simpa [actWord_cons] using humerge
          have : t + 1 < j := by omega
          exact hmin.2 (t + 1) this ‹MergesIn A x y (t + 1)›

theorem image_distance_le {n k : ℕ} (A : FiniteAutomaton n k)
    {x y : Fin n} {D : ℕ}
    (hD : ∀ x' y', x' ≠ y' → ∃ t, t ≤ D ∧ MergesIn A x' y' t)
    (a : Fin k) :
    A.step a x = A.step a y ∨
      ∃ t, t ≤ D ∧ MergesIn A (A.step a x) (A.step a y) t := by
  by_cases h : A.step a x = A.step a y
  · exact Or.inl h
  · exact Or.inr (hD _ _ h)

end Rime.Paper26
