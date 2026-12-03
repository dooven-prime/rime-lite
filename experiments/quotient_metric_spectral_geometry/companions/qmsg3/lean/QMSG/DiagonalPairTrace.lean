import QMSG.OrbitCountResolution
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace QMSG.MarkedWalk

open scoped Matrix Kronecker

attribute [local instance] Classical.decEq

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

/-- The two walks are independent until we restrict both endpoints to
the diagonal. Compressing first and then taking powers would impose
an additional synchronization condition at every intermediate step. -/
noncomputable def diagonalEmbedding (G : Type*) : Matrix (G × G) G ℤ :=
  fun i x => if i = (x, x) then 1 else 0

noncomputable def diagonalPairCount (label : A → G) (L : ℕ) : Matrix G G ℤ :=
  (diagonalEmbedding G)ᵀ * (adjacency label ⊗ₖ adjacency label) ^ L * diagonalEmbedding G

omit [Group G] in
private theorem diagonal_compression_apply (X : Matrix (G × G) (G × G) ℤ) (x y : G) :
    ((diagonalEmbedding G)ᵀ * X * diagonalEmbedding G) x y = X (x, x) (y, y) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, diagonalEmbedding, ite_mul, mul_ite]

omit [Group G] in
private theorem kronecker_self_pow (X : Matrix G G ℤ) (L : ℕ) :
    (X ⊗ₖ X) ^ L = (X ^ L) ⊗ₖ (X ^ L) := by
  induction L with
  | zero => simp
  | succ L ih => simp only [pow_succ, ih, Matrix.mul_kronecker_mul]

theorem diagonalPairCount_apply (label : A → G) (L : ℕ) (x y : G) :
    diagonalPairCount label L x y = count label L x y ^ 2 := by
  rw [diagonalPairCount, diagonal_compression_apply, kronecker_self_pow, Matrix.kronecker_apply,
    pow_adjacency_apply, pow_two]

noncomputable def pairedTwistedTrace (label : A → G) (L : ℕ) (h : G) : ℤ :=
  Matrix.trace (diagonalPairCount label L * leftTranslation h)

/-- The normalized version divides this integer by the centralizer
size to obtain the sum of squared endpoint counts on the orbit. -/
theorem pairedTwistedTrace_eq_centralizer_mul_orbitSquareSum
    (label : A → G) (L : ℕ) (h : G) :
    pairedTwistedTrace label L h =
      (centralizerSize h : ℤ) * ∑ g ∈ conjugateFinset h, count label L 1 g ^ 2 := by
  have he : pairedTwistedTrace label L h =
      ∑ x : G, count label L 1 (x⁻¹ * h * x) ^ 2 := by
    unfold pairedTwistedTrace Matrix.trace
    apply Finset.sum_congr rfl
    intro x _
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagonalPairCount_apply, leftTranslation,
      mul_ite, mul_one, mul_zero]
    have hs := count_left label L x⁻¹ x (h * x)
    simpa [mul_assoc] using congrArg (fun n : ℤ => n ^ 2) hs.symm
  exact he.trans (conjugate_sum_eq_centralizer_mul (fun g => count label L 1 g ^ 2) h)

end QMSG.MarkedWalk
