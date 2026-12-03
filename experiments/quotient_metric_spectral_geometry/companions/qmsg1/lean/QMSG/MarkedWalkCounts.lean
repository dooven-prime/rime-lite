import Mathlib.Data.Matrix.Basic
import Mathlib.Data.List.Nodup
import QMSG.WordMetric

namespace QMSG.MarkedWalk

open scoped BigOperators Matrix

attribute [local instance] Classical.decEq

variable {A G H : Type*} [Fintype A] [Group G] [Group H]

/-- One occurrence of each list of marked letters of the specified length. -/
noncomputable def words (A : Type*) [Fintype A] : ℕ → List (List A)
  | 0 => [[]]
  | s + 1 => (Finset.univ : Finset A).toList.flatMap
      (fun a => (words A s).map (List.cons a))

theorem mem_words_iff (s : ℕ) (w : List A) : w ∈ words A s ↔ w.length = s := by
  induction s generalizing w with
  | zero => simp [words]
  | succ s ih =>
    cases w with
    | nil => simp [words]
    | cons a w => simp [words, ih]

theorem words_nodup (s : ℕ) : (words A s).Nodup := by
  classical
  induction s with
  | zero => simp [words]
  | succ s ih =>
    rw [words, List.nodup_flatMap]
    constructor
    · intro a ha
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    · apply (Finset.nodup_toList _).pairwise_of_forall_ne
      intro a _ b _ hab
      simp [List.disjoint_left, Ne.symm hab]

def value (label : A → G) (w : List A) : G := (w.map label).prod

/-- Counts marked words, including separate letters with the same group value. -/
noncomputable def count (label : A → G) (s : ℕ) (x y : G) : ℤ := by
  classical
  exact ((words A s).countP (fun w => decide (x * value label w = y)) : ℤ)

theorem count_pos_iff (label : A → G) (s : ℕ) (x y : G) :
    0 < count label s x y ↔ ∃ w : List A, w.length = s ∧ x * value label w = y := by
  classical
  simp [count, List.countP_pos_iff, mem_words_iff]

theorem count_left (label : A → G) (s : ℕ) (g x y : G) :
    count label s (g * x) (g * y) = count label s x y := by
  classical
  simp [count, mul_assoc]

theorem count_zero (label : A → G) (x y : G) :
    count label 0 x y = (if x = y then 1 else 0) := by
  classical
  by_cases h : x = y <;> simp [count, words, value, h]

theorem count_succ (label : A → G) (s : ℕ) (x y : G) :
    count label (s + 1) x y = ∑ a, count label s (x * label a) y := by
  classical
  simp [count, words, List.countP_flatMap, List.countP_map, Function.comp_def,
    value, mul_assoc]

noncomputable def adjacency (label : A → G) : Matrix G G ℤ := by
  classical
  exact fun x y => ∑ a, if x * label a = y then 1 else 0

theorem pow_adjacency_apply [Fintype G] (label : A → G) (s : ℕ) (x y : G) :
    (adjacency label ^ s) x y = count label s x y := by
  classical
  induction s generalizing x y with
  | zero => simp [Matrix.one_apply, count_zero]
  | succ s ih =>
    rw [pow_succ', Matrix.mul_apply, count_succ]
    simp only [adjacency, ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp

/-- Symmetry uses a permutation of marks, not just inverse-closed support. -/
theorem adjacency_transpose (label : A → G) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) :
    (adjacency label)ᵀ = adjacency label := by
  classical
  ext x y
  simp only [Matrix.transpose_apply, adjacency]
  rw [← Equiv.sum_comp inv]
  apply Finset.sum_congr rfl
  intro a _
  have h : y * (label a)⁻¹ = x ↔ x * label a = y :=
    mul_inv_eq_iff_eq_mul.trans eq_comm
  simp only [hinv, h]

/-- The zero-one matrix identifying each element with its quotient value. -/
noncomputable def incidence (q : G →* H) : Matrix G H ℤ := by
  classical
  exact fun x h => if q x = h then 1 else 0

theorem adjacency_incidence [Fintype G] [Fintype H] (label : A → G) (q : G →* H) :
    adjacency label * incidence q = incidence q * adjacency (q ∘ label) := by
  classical
  ext x h
  simp only [Matrix.mul_apply, adjacency, incidence, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_mul]

theorem pow_adjacency_incidence [Fintype G] [Fintype H]
    (label : A → G) (q : G →* H) (s : ℕ) :
    adjacency label ^ s * incidence q = incidence q * adjacency (q ∘ label) ^ s := by
  classical
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, adjacency_incidence,
      Matrix.mul_assoc, ← pow_succ']

theorem count_pushforward [Fintype G] [Fintype H]
    (label : A → G) (q : G →* H) (s : ℕ) (x : G) (h : H) :
    (∑ y : G, if q y = h then count label s x y else 0) =
      count (q ∘ label) s (q x) h := by
  classical
  have hp := congrArg (fun m : Matrix G H ℤ => m x h) (pow_adjacency_incidence label q s)
  simpa [Matrix.mul_apply, incidence, pow_adjacency_apply, mul_ite, ite_mul] using hp

end QMSG.MarkedWalk
