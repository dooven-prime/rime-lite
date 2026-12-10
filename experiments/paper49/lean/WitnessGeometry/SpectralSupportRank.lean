import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-! Nonnegative, even, multiaffine spectra on a three-point product grid. -/

namespace WitnessGeometry.SpectralSupportRank

open Matrix
open scoped BigOperators
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sign (b : Bool) : ℝ := if b then 1 else -1

def frequency (b : Option Bool) : ℝ := b.elim 0 sign

def corner (v : ι → Bool) (i : ι) : ℝ := sign (v i)

def sample (z : ι → Option Bool) (i : ι) : ℝ := frequency (z i)

def weight (v : ι → Bool) (z : ι → ℝ) : ℝ :=
  ∏ i, (1 + corner v i * z i) / 2

def interpolate (f : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ v : ι → Bool, f (corner v) * weight v z

/-- Tensor products of affine factors satisfy the interpolation identity. -/
theorem interpolate_prod_affine (a b z : ι → ℝ) :
    interpolate (fun x => ∏ i, (a i + b i * x i)) z = ∏ i, (a i + b i * z i) := by
  classical
  simp only [interpolate, weight, corner, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i e => (a i + b i * sign e) * ((1 + sign e * z i) / 2))]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fintype.univ_bool, sign]
  ring

/-- In particular this applies to linear combinations of tensor products. -/
theorem interpolate_sum_prod_affine {κ : Type*} [Fintype κ]
    (c : κ → ℝ) (a b : κ → ι → ℝ) (z : ι → ℝ) :
    interpolate (fun x => ∑ j, c j * ∏ i, (a j i + b j i * x i)) z =
      ∑ j, c j * ∏ i, (a j i + b j i * z i) := by
  unfold interpolate
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·)
    (interpolate_prod_affine (a j) (b j) z)

def interpolateComplex (f : (ι → ℝ) → ℂ) (z : ι → ℝ) : ℂ :=
  ∑ v : ι → Bool, f (corner v) * (weight v z : ℂ)

theorem interpolateComplex_re (f : (ι → ℝ) → ℂ) (z : ι → ℝ) :
    (interpolateComplex f z).re = interpolate (fun x => (f x).re) z := by
  simp [interpolateComplex, interpolate, Complex.re_sum, Complex.mul_re]

theorem interpolateComplex_prod_affine (a b : ι → ℂ) (z : ι → ℝ) :
    interpolateComplex (fun x => ∏ i, (a i + b i * (x i : ℂ))) z =
      ∏ i, (a i + b i * (z i : ℂ)) := by
  classical
  simp only [interpolateComplex, weight, corner, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i e => (a i + b i * (sign e : ℂ)) * ((1 + (sign e : ℂ) * (z i : ℂ)) / 2))]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fintype.univ_bool, sign]
  ring

/-- Tensor interpolation also works for complex symbols sampled on a real
grid; real part then commutes with the same real interpolation weights. -/
theorem interpolateComplex_sum_prod_affine {κ : Type*} [Fintype κ]
    (c : κ → ℂ) (a b : κ → ι → ℂ) (z : ι → ℝ) :
    interpolateComplex (fun x => ∑ j, c j * ∏ i, (a j i + b j i * (x i : ℂ))) z =
      ∑ j, c j * ∏ i, (a j i + b j i * (z i : ℂ)) := by
  unfold interpolateComplex
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·)
    (interpolateComplex_prod_affine (a j) (b j) z)

def maskPoint (v m : ι → Bool) (i : ι) : Option Bool :=
  if m i then some (v i) else none

def opposite (v : ι → Bool) (i : ι) : Bool := !(v i)

omit [DecidableEq ι] in
private theorem weight_nonneg (v : ι → Bool) (z : ι → Option Bool) :
    0 ≤ weight v (sample z) := by
  apply Finset.prod_nonneg
  intro i _
  cases hv : v i <;> cases hz : z i with
  | none => norm_num [corner, sample, frequency, sign, hv, hz]
  | some b => cases b <;> norm_num [corner, sample, frequency, sign, hv, hz]

omit [DecidableEq ι] in
private theorem weight_mask_pos (v m : ι → Bool) :
    0 < weight v (sample (maskPoint v m)) := by
  apply Finset.prod_pos
  intro i _
  cases hv : v i <;> cases hm : m i <;>
    norm_num [corner, sample, frequency, sign, maskPoint, hv, hm]

omit [Fintype ι] [DecidableEq ι] in
private theorem maskPoint_injective (v : ι → Bool) : Function.Injective (maskPoint v) := by
  intro m n h
  funext i
  have hi := congrFun h i
  cases hm : m i <;> cases hn : n i <;> simp_all [maskPoint]

omit [Fintype ι] [DecidableEq ι] in
private theorem maskPoint_disjoint {v m n : ι → Bool}
    (hn : n ≠ fun _ => false) : maskPoint v m ≠ maskPoint (opposite v) n := by
  intro h
  apply hn
  funext i
  have hi := congrFun h i
  cases hv : v i <;> cases hm : m i <;> cases hni : n i <;>
    simp_all [maskPoint, opposite]

/-- Both opposite boxes are positive; use the second box without its origin. -/
theorem support_bound (f : (ι → ℝ) → ℝ)
    (hint : ∀ z, f (sample z) = interpolate f (sample z))
    (hnonneg : ∀ z, 0 ≤ f (sample z))
    (heven : ∀ v, f (corner (opposite v)) = f (corner v))
    (hne : ∃ z, f (sample z) ≠ 0) :
    2 ^ (Fintype.card ι + 1) - 1 ≤
      Fintype.card {z : ι → Option Bool // f (sample z) ≠ 0} := by
  classical
  have hc (v : ι → Bool) : 0 ≤ f (corner v) := by
    exact hnonneg (fun i => some (v i))
  obtain ⟨z, hz⟩ := hne
  have hex : ∃ v : ι → Bool, 0 < f (corner v) := by
    by_contra! h
    apply hz
    rw [hint z]
    unfold interpolate
    simp [show ∀ v, f (corner v) = 0 from fun v => le_antisymm (h v) (hc v)]
  obtain ⟨v, hv⟩ := hex
  have hp (u : ι → Bool) (hu : 0 < f (corner u)) (m : ι → Bool) :
      0 < f (sample (maskPoint u m)) := by
    rw [hint]
    exact lt_of_lt_of_le (mul_pos hu (weight_mask_pos u m))
      (Finset.single_le_sum (f := fun v => f (corner v) * weight v (sample (maskPoint u m)))
        (fun j _ => mul_nonneg (hc j) (weight_nonneg _ _)) (Finset.mem_univ u))
  let Z := {m : ι → Bool // m ≠ fun _ => false}
  let S := {z : ι → Option Bool // f (sample z) ≠ 0}
  let embed : (ι → Bool) ⊕ Z → S := Sum.elim
    (fun m => ⟨maskPoint v m, (hp v hv m).ne'⟩)
    (fun m => ⟨maskPoint (opposite v) m, (hp (opposite v) (by rwa [heven]) m).ne'⟩)
  have hinj : Function.Injective embed := by
    intro a b h
    have e := congrArg Subtype.val h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (maskPoint_injective v e)
    · exact False.elim (maskPoint_disjoint b.property e)
    · exact False.elim (maskPoint_disjoint a.property e.symm)
    · exact congrArg Sum.inr (Subtype.ext (maskPoint_injective (opposite v) e))
  have hcard := Fintype.card_le_of_injective embed hinj
  have hzcard : Fintype.card Z = 2 ^ Fintype.card ι - 1 := by
    dsimp [Z]
    rw [Fintype.card_subtype_compl (fun m : ι → Bool => m = fun _ => false)]
    simp
  rw [Fintype.card_sum, hzcard, Fintype.card_fun, Fintype.card_bool] at hcard
  rw [pow_succ]
  have : 0 < 2 ^ Fintype.card ι := pow_pos (by decide) _
  change _ ≤ Fintype.card {z : ι → Option Bool // f (sample z) ≠ 0} at hcard
  omega

/-- Diagonal rank is exactly spectral support. This formulation also covers a
diagonal obtained from a compressed matrix by changing basis. -/
theorem diagonal_rank_bound (f : (ι → ℝ) → ℝ)
    (hint : ∀ z, f (sample z) = interpolate f (sample z))
    (hnonneg : ∀ z, 0 ≤ f (sample z))
    (heven : ∀ v, f (corner (opposite v)) = f (corner v))
    (hne : ∃ z, f (sample z) ≠ 0) :
    2 ^ (Fintype.card ι + 1) - 1 ≤
      (Matrix.diagonal (fun z : ι → Option Bool => f (sample z))).rank := by
  classical
  rw [Matrix.rank_diagonal]
  exact support_bound f hint hnonneg heven hne

open scoped ComplexOrder in
/-- A positive semidefinite diagonal compression certifies the same rank
lower bound on the original matrix. No invertibility is needed for the
rectangular matrix of modes. -/
theorem matrix_rank_bound_of_psd_compression {X : Type*} [Fintype X]
    (A : Matrix X X ℂ) (U : Matrix X (ι → Option Bool) ℂ)
    (f : (ι → ℝ) → ℝ)
    (hpsd : (Uᴴ * A * U).PosSemidef)
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun z => (f (sample z) : ℂ)))
    (hint : ∀ z, f (sample z) = interpolate f (sample z))
    (heven : ∀ v, f (corner (opposite v)) = f (corner v))
    (hne : Uᴴ * A * U ≠ 0) :
    2 ^ (Fintype.card ι + 1) - 1 ≤ A.rank := by
  classical
  have hnonneg (z : ι → Option Bool) : 0 ≤ f (sample z) := by
    have hd : 0 ≤ (Uᴴ * A * U) z z := hpsd.diag_nonneg
    rw [hdiag, Matrix.diagonal_apply_eq] at hd
    exact Complex.zero_le_real.mp hd
  have hex : ∃ z, f (sample z) ≠ 0 := by
    by_contra! h
    apply hne
    rw [hdiag]
    simp [h]
  calc
    _ ≤ Fintype.card {z : ι → Option Bool // f (sample z) ≠ 0} :=
      support_bound f hint hnonneg heven hex
    _ = (Uᴴ * A * U).rank := by
      rw [hdiag, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => by simp)
    _ ≤ (Uᴴ * A).rank := Matrix.rank_mul_le_left _ _
    _ ≤ A.rank := Matrix.rank_mul_le_right _ _

end

end WitnessGeometry.SpectralSupportRank
