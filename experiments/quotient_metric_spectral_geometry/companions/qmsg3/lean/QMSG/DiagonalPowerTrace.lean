import QMSG.OrbitCountResolution
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace QMSG.MarkedWalk

open scoped Matrix BigOperators

attribute [local instance] Classical.decEq

variable {I G A : Type*} [Fintype I] [Fintype G] [Group G] [Fintype A]

/-- The tensor product on indexed tuples; different factors may use
different length contracts. -/
def tupleProduct (K : I → Matrix G G ℤ) : Matrix (I → G) (I → G) ℤ :=
  fun x y => ∏ i, K i (x i) (y i)

omit [Group G] in
theorem tupleProduct_mul (K H : I → Matrix G G ℤ) :
    tupleProduct (fun i => K i * H i) = tupleProduct K * tupleProduct H := by
  ext x y
  simp only [tupleProduct, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

omit [Group G] [Fintype G] in
theorem tupleProduct_one : tupleProduct (fun _ : I => (1 : Matrix G G ℤ)) = 1 := by
  classical
  ext x y
  simp only [tupleProduct, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [Group G] in
theorem tupleProduct_pow (K : I → Matrix G G ℤ) (L : ℕ) :
    tupleProduct K ^ L = tupleProduct (fun i => K i ^ L) := by
  induction L with
  | zero => simpa only [pow_zero] using (tupleProduct_one (I := I) (G := G)).symm
  | succ L ih => simp only [pow_succ, ih, tupleProduct_mul]

noncomputable def tupleDiagonal (I G : Type*) : Matrix (I → G) G ℤ :=
  fun u x => if u = (fun _ => x) then 1 else 0

/-- Restrict only the start and end tuples to constant tuples. -/
noncomputable def diagonalProduct (K : I → Matrix G G ℤ) : Matrix G G ℤ :=
  (tupleDiagonal I G)ᵀ * tupleProduct K * tupleDiagonal I G

omit [Group G] in
theorem diagonalProduct_apply (K : I → Matrix G G ℤ) (x y : G) :
    diagonalProduct K x y = ∏ i, K i x y := by
  simp [diagonalProduct, tupleDiagonal, tupleProduct, Matrix.mul_apply,
    Matrix.transpose_apply, ite_mul, mul_ite]

noncomputable def productTwistedTrace (K : I → Matrix G G ℤ) (h : G) : ℤ :=
  Matrix.trace (diagonalProduct K * leftTranslation h)

/-- Any combination of left-invariant count matrices can be observed
on the same endpoints with one diagonal tensor contraction. -/
theorem productTwistedTrace_eq_orbitProduct (K : I → Matrix G G ℤ)
    (hK : ∀ i (x y : G), K i x y = K i 1 (x⁻¹ * y)) (h : G) :
    productTwistedTrace K h =
      (centralizerSize h : ℤ) * ∑ z ∈ conjugateFinset h, ∏ i, K i 1 z := by
  have he : productTwistedTrace K h = ∑ x : G, ∏ i, K i 1 (x⁻¹ * h * x) := by
    unfold productTwistedTrace Matrix.trace
    apply Finset.sum_congr rfl
    intro x _
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagonalProduct_apply, leftTranslation,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.prod_congr rfl fun i _ => by simpa only [mul_assoc] using hK i x (h * x)
  exact he.trans (conjugate_sum_eq_centralizer_mul (fun z => ∏ i, K i 1 z) h)

theorem tuplePowerTrace_eq_productTwistedTrace (K : I → Matrix G G ℤ) (L : ℕ) (h : G) :
    Matrix.trace ((tupleDiagonal I G)ᵀ * (tupleProduct K) ^ L *
      tupleDiagonal I G * leftTranslation h) =
      productTwistedTrace (fun i => K i ^ L) h := by
  unfold productTwistedTrace diagonalProduct
  rw [tupleProduct_pow]

noncomputable def powerTwistedTrace (label : A → G) (L r : ℕ) (h : G) : ℤ :=
  productTwistedTrace (fun _ : Fin r => adjacency label ^ L) h

theorem powerTwistedTrace_eq_orbitMoment (label : A → G) (L r : ℕ) (h : G) :
    powerTwistedTrace label L r h =
      (centralizerSize h : ℤ) * ∑ z ∈ conjugateFinset h, count label L 1 z ^ r := by
  unfold powerTwistedTrace
  rw [productTwistedTrace_eq_orbitProduct]
  · simp [pow_adjacency_apply]
  · intro i x y
    simp only [pow_adjacency_apply]
    have he := count_left label L x⁻¹ x y
    simpa using he.symm

end QMSG.MarkedWalk
