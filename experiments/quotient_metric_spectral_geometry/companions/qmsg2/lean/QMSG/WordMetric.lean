import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Shortest costs are defined from actual words over a marked symmetric
alphabet. No metric axioms or shortest-word witnesses are assumed. -/

namespace QMSG

universe u v

structure GeneratingAlphabet (A : Type u) (G : Type v) [Group G] where
  letter : A → G
  inverse : A → A
  letter_inverse : ∀ a, letter (inverse a) = (letter a)⁻¹
  generates : ∀ g : G, ∃ w : List A, (w.map letter).prod = g

namespace GeneratingAlphabet

variable {A : Type u} {G : Type v} [Group G]

def value (M : GeneratingAlphabet A G) (w : List A) : G :=
  (w.map M.letter).prod

@[simp] theorem value_nil (M : GeneratingAlphabet A G) : M.value [] = 1 := rfl

@[simp] theorem value_cons (M : GeneratingAlphabet A G) (a : A) (w : List A) :
    M.value (a :: w) = M.letter a * M.value w := rfl

@[simp] theorem value_append (M : GeneratingAlphabet A G) (u w : List A) :
    M.value (u ++ w) = M.value u * M.value w := by
  simp [value]

theorem value_inverse (M : GeneratingAlphabet A G) (w : List A) :
    M.value (w.reverse.map M.inverse) = (M.value w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [List.reverse_cons, List.map_append, M.value_append]
      simpa only [List.map_singleton, value_cons, value_nil, mul_one,
        M.letter_inverse, mul_inv_rev] using
        congrArg (fun x => x * (M.letter a)⁻¹) ih

private theorem cost_exists (M : GeneratingAlphabet A G) (g : G) :
    ∃ n : ℕ, ∃ w : List A, M.value w = g ∧ w.length = n := by
  obtain ⟨w, hw⟩ := M.generates g
  exact ⟨w.length, w, hw, rfl⟩

noncomputable def wordLength (M : GeneratingAlphabet A G) (g : G) : ℕ := by
  classical
  exact Nat.find (cost_exists M g)

theorem wordLength_attained (M : GeneratingAlphabet A G) (g : G) :
    ∃ w : List A, M.value w = g ∧ w.length = M.wordLength g := by
  classical
  exact Nat.find_spec (cost_exists M g)

theorem wordLength_le (M : GeneratingAlphabet A G) {g : G} {w : List A}
    (hw : M.value w = g) : M.wordLength g ≤ w.length := by
  classical
  exact Nat.find_min' (cost_exists M g) ⟨w, hw, rfl⟩

@[simp] theorem wordLength_one (M : GeneratingAlphabet A G) : M.wordLength 1 = 0 := by
  have h := M.wordLength_le (w := []) (g := 1) (by simp)
  simpa using h

theorem wordLength_mul_le (M : GeneratingAlphabet A G) (g h : G) :
    M.wordLength (g * h) ≤ M.wordLength g + M.wordLength h := by
  obtain ⟨u, hu, hlu⟩ := M.wordLength_attained g
  obtain ⟨w, hw, hlw⟩ := M.wordLength_attained h
  have hv : M.value (u ++ w) = g * h := by simp [hu, hw]
  simpa [hlu, hlw] using M.wordLength_le hv

@[simp] theorem wordLength_inv (M : GeneratingAlphabet A G) (g : G) :
    M.wordLength g⁻¹ = M.wordLength g := by
  have bound : ∀ g : G, M.wordLength g⁻¹ ≤ M.wordLength g := by
    intro g
    obtain ⟨w, hw, hlw⟩ := M.wordLength_attained g
    have hv : M.value (w.reverse.map M.inverse) = g⁻¹ := by rw [M.value_inverse, hw]
    simpa [hlw] using M.wordLength_le hv
  exact Nat.le_antisymm (bound g) (by simpa using bound g⁻¹)

theorem wordLength_eq_zero_iff (M : GeneratingAlphabet A G) (g : G) :
    M.wordLength g = 0 ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨w, hw, hlw⟩ := M.wordLength_attained g
    have : w = [] := List.length_eq_zero_iff.mp (hlw.trans h)
    simpa [this] using hw.symm
  · rintro rfl
    exact M.wordLength_one

end GeneratingAlphabet
end QMSG
