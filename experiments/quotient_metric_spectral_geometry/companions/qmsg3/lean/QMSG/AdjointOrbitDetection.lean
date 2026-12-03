import QMSG.MarkedWalkCounts
import Mathlib.LinearAlgebra.Matrix.Trace

namespace QMSG.MarkedWalk

attribute [local instance] Classical.decEq

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

/-- Matrix of left translation acting on functions by x ↦ f(h⁻¹*x). -/
noncomputable def leftTranslation (h : G) : Matrix G G ℤ := by
  classical
  exact fun x y => if x = h * y then 1 else 0

/-- Integer version of the twisted trace, prior to normalization. -/
noncomputable def twistedCountTrace (label : A → G) (L : ℕ) (h : G) : ℤ :=
  Matrix.trace (adjacency label ^ L * leftTranslation h)

theorem twistedCountTrace_eq_conjugate_sum (label : A → G) (L : ℕ) (h : G) :
    twistedCountTrace label L h = ∑ x : G, count label L 1 (x⁻¹ * h * x) := by
  classical
  unfold twistedCountTrace Matrix.trace
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.diag_apply, Matrix.mul_apply, pow_adjacency_apply, leftTranslation,
    mul_ite, mul_one, mul_zero]
  have he := count_left label L x⁻¹ x (h * x)
  simpa [mul_assoc] using he.symm

theorem twistedCountTrace_conjugate (label : A → G) (L : ℕ) (h s : G) :
    twistedCountTrace label L (s * h * s⁻¹) = twistedCountTrace label L h := by
  rw [twistedCountTrace_eq_conjugate_sum, twistedCountTrace_eq_conjugate_sum,
    ← Equiv.sum_comp (Equiv.mulLeft s⁻¹) (fun x => count label L 1 (x⁻¹ * h * x))]
  simp [mul_assoc]

omit [Fintype G] in
/-- A mark permutation is an exact symmetry of labelled counts, not
an averaging operation on the endpoints. -/
theorem count_mulEquiv_of_markPermutation (label : A → G) (e : G ≃* G) (π : A ≃ A)
    (hπ : ∀ a, label (π a) = e (label a)) (L : ℕ) (x y : G) :
    count label L (e x) (e y) = count label L x y := by
  induction L generalizing x with
  | zero => simp [count_zero]
  | succ L ih =>
    rw [count_succ, count_succ]
    calc
      _ = ∑ a, count label L (e x * label (π a)) (e y) := (Equiv.sum_comp π _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hπ, ← map_mul, ih]

theorem count_inverse_of_symmetric_marks (label : A → G) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (L : ℕ) (g : G) :
    count label L 1 g⁻¹ = count label L 1 g := by
  have hs : (adjacency label ^ L).transpose = adjacency label ^ L := by
    rw [Matrix.transpose_pow, adjacency_transpose label inv hinv]
  have he := congrArg (fun (M : Matrix G G ℤ) => M 1 g) hs
  have hc : count label L g 1 = count label L 1 g := by
    simpa only [Matrix.transpose_apply, pow_adjacency_apply] using he
  have hleft : count label L g 1 = count label L 1 g⁻¹ := by
    simpa using count_left label L g 1 g⁻¹
  exact hleft.symm.trans hc

omit [Fintype G] in
private theorem count_nonnegative (label : A → G) (L : ℕ) (g : G) :
    0 ≤ count label L 1 g := by
  classical
  unfold count
  positivity

theorem twistedCountTrace_pos_iff (label : A → G) (L : ℕ) (h : G) :
    0 < twistedCountTrace label L h ↔
      ∃ x : G, ∃ w : List A, w.length = L ∧ value label w = x⁻¹ * h * x := by
  rw [twistedCountTrace_eq_conjugate_sum, Finset.sum_pos_iff_of_nonneg
    (fun x _ => count_nonnegative label L (x⁻¹ * h * x))]
  simp [count_pos_iff]

/-- The first positive twisted trace observes the least cost anywhere
in the orbit; it does not assert recovery of the named target cost. -/
theorem first_twistedCountTrace_pos (M : GeneratingAlphabet A G) (h : G) {D : ℕ}
    (hD : IsLeast {n : ℕ | ∃ x : G, M.wordLength (x⁻¹ * h * x) = n} D) :
    IsLeast {n : ℕ | 0 < twistedCountTrace M.letter n h} D := by
  obtain ⟨x, hx⟩ := hD.1
  obtain ⟨w, hw, hlen⟩ := M.wordLength_attained (x⁻¹ * h * x)
  refine ⟨(twistedCountTrace_pos_iff _ _ _).2 ⟨x, w, hlen.trans hx, hw⟩, ?_⟩
  intro L hL
  obtain ⟨y, z, hzl, hz⟩ := (twistedCountTrace_pos_iff _ _ _).1 hL
  exact (hD.2 ⟨y, rfl⟩).trans ((M.wordLength_le (w := z) hz).trans_eq hzl)

end QMSG.MarkedWalk
