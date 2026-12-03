import QMSG.SL2AdjacentKernel
import QMSG.ConjugacyCost

namespace QMSG.SL2Tower

open scoped Matrix MatrixGroups

variable (d m : ℕ) [NeZero d] [NeZero m]

theorem scaleMatrix_mul_left (X : Mat (d * m)) (A : Mat m) :
    X * scaleMatrix d m A = scaleMatrix d m ((reduceBase d m).mapMatrix X * A) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, scaleMatrix, scaleEntry_mul_left]

theorem scaleMatrix_mul_right (A : Mat m) (X : Mat (d * m)) :
    scaleMatrix d m A * X = scaleMatrix d m (A * (reduceBase d m).mapMatrix X) := by
  have h (a : ZMod m) (x : ZMod (d * m)) :
      scaleEntry d m a * x = scaleEntry d m (a * reduceBase d m x) := by
    rw [mul_comm (scaleEntry d m a) x, scaleEntry_mul_left, mul_comm (reduceBase d m x) a]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, scaleMatrix, h]

theorem exists_depth_coordinates (g : SL(2, ZMod (d * m)))
    (hg : adjacentReduction d m g = 1) : ∃ A : Mat m, g.val = 1 + scaleMatrix d m A := by
  have hr : (reduceLow d m).mapMatrix (g.val - 1) = 0 := by
    have he : (reduceLow d m).mapMatrix g.val = 1 := congrArg Subtype.val hg
    rw [map_sub, he, map_one, sub_self]
  have hex (i j : Fin 2) : ∃ a, scaleEntry d m a = (g.val - 1) i j :=
    (exists_scaleEntry_iff d m _).2 (congrFun (congrFun hr i) j)
  choose A hA using hex
  have he : scaleMatrix d m A = g.val - 1 := by
    ext i j
    exact hA i j
  refine ⟨A, ?_⟩
  rw [he]
  abel

theorem depth_conjugate_matrix (g s : SL(2, ZMod (d * m))) {A : Mat m}
    (hg : g.val = 1 + scaleMatrix d m A) :
    (s * g * s⁻¹).val =
      1 + scaleMatrix d m ((baseReduction d m s).val * A * (baseReduction d m s)⁻¹.val) := by
  have hs : s.val * s⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel s)
  change s.val * g.val * s⁻¹.val = _
  rw [hg, mul_add, add_mul, mul_one, hs, scaleMatrix_mul_left, scaleMatrix_mul_right, ← map_inv]
  rfl

/-- For d = p^i and m = p^(j-i), conjugators need only agree at depth
j-i. There is no square-zero assumption here. -/
theorem depth_conjugates_eq (g s t : SL(2, ZMod (d * m)))
    (hg : adjacentReduction d m g = 1) (hst : baseReduction d m s = baseReduction d m t) :
    s * g * s⁻¹ = t * g * t⁻¹ := by
  obtain ⟨A, hA⟩ := exists_depth_coordinates d m g hg
  apply Subtype.ext
  rw [depth_conjugate_matrix d m g s hA, depth_conjugate_matrix d m g t hA, hst]

theorem depth_conjugate_cost_gap {A : Type*} (M : GeneratingAlphabet A (SL(2, ZMod (d * m))))
    (hq : Function.Surjective (baseReduction d m)) (g s : SL(2, ZMod (d * m)))
    (hg : adjacentReduction d m g = 1) :
    M.wordLength (s * g * s⁻¹) ≤ M.wordLength g +
        2 * (M.map (baseReduction d m) hq).wordLength (baseReduction d m s) ∧
      M.wordLength g ≤ M.wordLength (s * g * s⁻¹) +
        2 * (M.map (baseReduction d m) hq).wordLength (baseReduction d m s) :=
  M.conjugate_cost_gap_le_quotient (baseReduction d m) hq s g _ fun t ht =>
    depth_conjugates_eq d m g t s hg ht

end QMSG.SL2Tower
