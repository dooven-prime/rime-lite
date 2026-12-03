import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Roots

namespace QMSG.OrbitMoments

open scoped BigOperators Matrix

def moment (m : Multiset ℤ) (k : ℕ) : ℤ := (m.map (· ^ k)).sum

theorem moment_zero (m : Multiset ℤ) : moment m 0 = m.card := by
  simp [moment]

/-- Use the actual multiplicities of values, including zero. -/
private theorem moment_eq_weighted (m : Multiset ℤ) (s : Finset ℤ)
    (hs : m.toFinset ⊆ s) (k : ℕ) :
    moment m k = ∑ x ∈ s, (m.count x : ℤ) * x ^ k := by
  rw [← Finset.sum_subset hs (fun x _ hx => by
    have hn : x ∉ m := by simpa using hx
    simp [Multiset.count_eq_zero_of_notMem hn])]
  simpa [moment, nsmul_eq_mul] using (Finset.sum_multiset_map_count m (fun x => x ^ k))

/-- Vandermonde uniqueness over the integers; the weights in this
local statement can even be signed. -/
theorem weights_eq_of_moments (s : Finset ℤ) (a b : ℤ → ℤ)
    (h : ∀ k < s.card, (∑ x ∈ s, a x * x ^ k) = ∑ x ∈ s, b x * x ^ k) :
    ∀ x ∈ s, a x = b x := by
  classical
  let e := s.equivFin.symm
  let nodes (i : Fin s.card) := (e i).val
  let A := (Matrix.vandermonde nodes)ᵀ
  have hn : A.det ≠ 0 := by
    rw [show A = (Matrix.vandermonde nodes)ᵀ from rfl, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective)
  have hs (c : ℤ → ℤ) (k : ℕ) :
      (∑ i, c (nodes i) * (nodes i) ^ k) = ∑ x ∈ s, c x * x ^ k := by
    calc
      _ = ∑ i : ↥s, c i.val * i.val ^ k := Equiv.sum_comp e _
      _ = _ := Finset.sum_coe_sort s (fun x : ℤ => c x * x ^ k)
  have he : A *ᵥ (a ∘ nodes) = A *ᵥ (b ∘ nodes) := by
    funext k
    simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Function.comp_apply, mul_comm ((nodes _) ^ _), hs]
    exact h k k.isLt
  have heq := Matrix.mulVec_injective_of_det_ne_zero hn he
  intro x hx
  simpa [e, nodes] using congrFun heq (s.equivFin ⟨x, hx⟩)

theorem histogram_eq_of_sparse_moments (m n : Multiset ℤ) (r : ℕ)
    (hm : m.toFinset.card ≤ r) (hn : n.toFinset.card ≤ r)
    (h : ∀ k < 2 * r, moment m k = moment n k) : m = n := by
  classical
  let s := m.toFinset ∪ n.toFinset
  have hms : m.toFinset ⊆ s := Finset.subset_union_left
  have hns : n.toFinset ⊆ s := Finset.subset_union_right
  have hs : s.card ≤ 2 * r := by
    have hle := Finset.card_union_le m.toFinset n.toFinset
    dsimp [s]
    omega
  have he : ∀ x ∈ s, (m.count x : ℤ) = (n.count x : ℤ) :=
    weights_eq_of_moments s _ _ (fun k hk => by
      rw [← moment_eq_weighted m s hms, ← moment_eq_weighted n s hns]
      exact h k (hk.trans_le hs))
  ext x
  by_cases hx : x ∈ s
  · exact_mod_cast he x hx
  · have hzero (v : Multiset ℤ) (hv : v.toFinset ⊆ s) : v.count x = 0 :=
      Multiset.count_eq_zero_of_notMem (fun hmem => hx (hv (Multiset.mem_toFinset.mpr hmem)))
    rw [hzero m hms, hzero n hns]

section Newton

variable {I : Type*} [Fintype I]

def histogram (f : I → ℤ) : Multiset ℤ := (Finset.univ : Finset I).val.map f

theorem histogram_moment (f : I → ℤ) (k : ℕ) :
    moment (histogram f) k = ∑ i, f i ^ k := by
  rw [moment, histogram, Multiset.map_map]
  rfl

private theorem eval_psum (f : I → ℤ) (k : ℕ) :
    MvPolynomial.aeval f (MvPolynomial.psum I ℤ k) = ∑ i, f i ^ k := by
  simp [MvPolynomial.psum]

private theorem eval_newton (f : I → ℤ) (k : ℕ) :
    (k : ℤ) * (histogram f).esymm k = (-1 : ℤ) ^ (k + 1) *
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1 : ℤ) ^ a.1 * (histogram f).esymm a.1 * (∑ i, f i ^ a.2) := by
  have he := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum I ℤ k)
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, eval_psum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, histogram] using he

/-- Newton's identities recover the root multiset, with multiplicities,
from the first n positive moments on n positions. -/
theorem histogram_eq_of_first_moments (f g : I → ℤ)
    (h : ∀ k, 0 < k → k ≤ Fintype.card I →
      moment (histogram f) k = moment (histogram g) k) : histogram f = histogram g := by
  classical
  have he : ∀ k ≤ Fintype.card I, (histogram f).esymm k = (histogram g).esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rcases k.eq_zero_or_pos with rfl | hpos
      · have hzero (a : I → ℤ) : (histogram a).esymm 0 = 1 := by
          simpa only [histogram, MvPolynomial.esymm_zero, map_one] using
            (MvPolynomial.aeval_esymm_eq_multiset_esymm I ℤ 0 a).symm
        rw [hzero, hzero]
      have hm : (k : ℤ) * (histogram f).esymm k = (k : ℤ) * (histogram g).esymm k := by
        rw [eval_newton, eval_newton]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨hs, ht⟩ := Finset.mem_filter.mp ha
        have hs' := Finset.mem_antidiagonal.mp hs
        have hp := h a.2 (by omega) (by omega)
        rw [histogram_moment, histogram_moment] at hp
        rw [ih _ ht (by omega), hp]
      have hne : (k : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact mul_left_cancel₀ hne hm
  have hc (f : I → ℤ) : (histogram f).card = Fintype.card I := by simp [histogram]
  have hp : ((histogram f).map fun x => Polynomial.X - Polynomial.C x).prod =
      ((histogram g).map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc, hc]
    apply Finset.sum_congr rfl
    intro k hk
    rw [he k (by simpa using hk)]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

end Newton

end QMSG.OrbitMoments
