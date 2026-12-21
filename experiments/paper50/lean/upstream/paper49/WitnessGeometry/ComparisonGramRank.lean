import WitnessGeometry.ComparisonFourier
import WitnessGeometry.ProductVariance
import WitnessGeometry.SpectralSupportRank
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.BigOperators

/-! From an actual array on a four-point product to a centered Gram rank
certificate. No assumptions on how the array was generated are needed. -/

namespace WitnessGeometry.ComparisonGramRank

open Matrix
open scoped BigOperators ComplexOrder
open ComparisonFourier (Axis affineSymbol)
open SpectralSupportRank (corner sample opposite interpolate)

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

abbrev Grid (ι : Type*) := ι → Axis

def squaredDistance (X : Matrix (Grid ι) β ℝ) (x y : Grid ι) : ℝ :=
  ∑ j, (X x j - X y j) ^ 2

def comparison (x y : Grid ι) (i : ι) : Ordering := compare (x i) (y i)

def ComparisonInvariant (X : Matrix (Grid ι) β ℝ) : Prop :=
  ∀ ⦃x y u v⦄, comparison x y = comparison u v → squaredDistance X x y = squaredDistance X u v

def projection (ι : Type*) [Fintype ι] : Matrix (Grid ι) (Grid ι) ℂ :=
  ComparisonFourier.tensor (fun _ : ι => ComparisonFourier.center)

def modes (ι : Type*) [Fintype ι] : Matrix (Grid ι) (ι → Option Bool) ℂ :=
  ComparisonFourier.tensor (fun _ : ι => ComparisonFourier.centeredModes)

def complexArray (X : Matrix (Grid ι) β ℝ) : Matrix (Grid ι) β ℂ :=
  X.map Complex.ofReal

def centeredArray (X : Matrix (Grid ι) β ℝ) : Matrix (Grid ι) β ℂ :=
  projection ι * complexArray X

def gram (X : Matrix (Grid ι) β ℝ) : Matrix (Grid ι) (Grid ι) ℂ :=
  centeredArray X * (centeredArray X)ᴴ

def distanceMatrix (X : Matrix (Grid ι) β ℝ) : Matrix (Grid ι) (Grid ι) ℂ :=
  fun x y => squaredDistance X x y

def rawFactor (o : Ordering) : Matrix Axis Axis ℂ :=
  fun i j => if compare i j = o then 1 else 0

private theorem rawFactor_center (o : Ordering) :
    ComparisonFourier.center * rawFactor o * ComparisonFourier.center =
      ComparisonFourier.factor o := by
  have heq : rawFactor .eq = 1 := by ext i j; simp [rawFactor, Matrix.one_apply]
  have hlt : rawFactor .lt = ComparisonFourier.upper := by
    ext i j
    rw [ComparisonFourier.upper_apply]
    simp [rawFactor, compare_lt_iff_lt]
  have hgt : rawFactor .gt = (ComparisonFourier.upper)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, ComparisonFourier.upper_apply]
    simp [rawFactor, compare_gt_iff_gt]
  cases o <;> simp [hlt, heq, hgt, ComparisonFourier.factor, ComparisonFourier.center_mul_center]

theorem center_comparison_tensor (o : ι → Ordering) :
    projection ι * ComparisonFourier.tensor (fun i => rawFactor (o i)) * projection ι =
      ComparisonFourier.tensor (fun i => ComparisonFourier.factor (o i)) := by
  rw [projection, ComparisonFourier.tensor_mul, ComparisonFourier.tensor_mul]
  exact congrArg ComparisonFourier.tensor (funext fun i => rawFactor_center (o i))

omit [DecidableEq ι] in
private theorem prod_rawFactor (o : ι → Ordering) (x y : Grid ι) :
    (∏ i, rawFactor (o i) (x i) (y i)) = if comparison x y = o then 1 else 0 := by
  classical
  by_cases h : comparison x y = o
  · subst o
    simp [rawFactor, comparison]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, comparison x y i ≠ o i := by simpa [funext_iff] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem distanceMatrix_eq_comparison_sum (X : Matrix (Grid ι) β ℝ)
    (h : ComparisonInvariant X) :
    ∃ c : (ι → Ordering) → ℝ, distanceMatrix X =
      ∑ o, (c o : ℂ) • ComparisonFourier.tensor (fun i => rawFactor (o i)) := by
  classical
  let S : Grid ι × Grid ι → ι → Ordering := fun p => comparison p.1 p.2
  let D : Grid ι × Grid ι → ℝ := fun p => squaredDistance X p.1 p.2
  have hh : D.FactorsThrough S := fun _ _ he => h he
  let c := Function.extend S D (fun _ => 0)
  refine ⟨c, ?_⟩
  ext x y
  have hc : c (comparison x y) = squaredDistance X x y := hh.extend_apply (fun _ => 0) (x, y)
  simp only [distanceMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ComparisonFourier.tensor, prod_rawFactor, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, hc]

def rowSquares (X : Matrix (Grid ι) β ℝ) : Matrix (Grid ι) (Grid ι) ℂ :=
  fun x _ => ∑ j, (X x j : ℂ) ^ 2

omit [Fintype ι] [DecidableEq ι] in
private theorem distanceMatrix_expansion (X : Matrix (Grid ι) β ℝ) :
    distanceMatrix X = rowSquares X + (rowSquares X)ᵀ -
      (2 : ℂ) • (complexArray X * (complexArray X)ᴴ) := by
  ext x y
  simp only [distanceMatrix, squaredDistance, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_sub, Matrix.sub_apply, Matrix.add_apply, rowSquares, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, complexArray,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rowSquares_mul_projection [Nonempty ι] (X : Matrix (Grid ι) β ℝ) :
    rowSquares X * projection ι = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.zero_apply, rowSquares, ← Finset.mul_sum, projection,
    ComparisonFourier.tensor_center_col_sum, mul_zero]

private theorem projection_mul_rowSquares_transpose [Nonempty ι] (X : Matrix (Grid ι) β ℝ) :
    projection ι * (rowSquares X)ᵀ = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.transpose_apply, rowSquares,
    ← Finset.sum_mul, projection, ComparisonFourier.tensor_center_row_sum, zero_mul]

/-- The real distance array determines the centered Gram, expressed here
over the complex field only to permit Fourier compression. -/
theorem gram_of_distanceMatrix [Nonempty ι] (X : Matrix (Grid ι) β ℝ) :
    gram X = (-1 / 2 : ℂ) • (projection ι * distanceMatrix X * projection ι) := by
  have hg : projection ι * (complexArray X * (complexArray X)ᴴ) * projection ι = gram X := by
    simp only [gram, centeredArray, Matrix.conjTranspose_mul, projection,
      ComparisonFourier.tensor_center_adjoint, Matrix.mul_assoc]
  have he : projection ι * distanceMatrix X * projection ι = (-2 : ℂ) • gram X := by
    simp only [distanceMatrix_expansion, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_assoc (projection ι) (rowSquares X), rowSquares_mul_projection,
      projection_mul_rowSquares_transpose, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_sub,
      hg, neg_smul]
  rw [he, smul_smul]
  norm_num

theorem gram_psd (X : Matrix (Grid ι) β ℝ) : (gram X).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem gram_rank (X : Matrix (Grid ι) β ℝ) : (gram X).rank = (centeredArray X).rank :=
  Matrix.rank_self_mul_conjTranspose _

private theorem projection_gram (X : Matrix (Grid ι) β ℝ) :
    projection ι * gram X * projection ι = gram X := by
  have hP : projection ι * projection ι = projection ι :=
    ComparisonFourier.tensor_center_idempotent
  have hA : (projection ι)ᴴ = projection ι := ComparisonFourier.tensor_center_adjoint
  simp only [gram, centeredArray, Matrix.conjTranspose_mul, hA]
  calc
    _ = (projection ι * projection ι) * complexArray X * (complexArray X)ᴴ *
        (projection ι * projection ι) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hP, Matrix.mul_assoc]

theorem mode_compression_ne_zero (X : Matrix (Grid ι) β ℝ) (hne : centeredArray X ≠ 0) :
    (modes ι)ᴴ * gram X * modes ι ≠ 0 := by
  let c : ℂ := 4 ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu : modes ι * (modes ι)ᴴ = c • projection ι :=
    ComparisonFourier.tensor_centeredModes_mul_adjoint
  intro h
  have e : (c * c) • gram X = 0 := calc
    _ = (modes ι * (modes ι)ᴴ) * gram X * (modes ι * (modes ι)ᴴ) := by
      rw [hu, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, projection_gram, smul_smul]
    _ = modes ι * ((modes ι)ᴴ * gram X * modes ι) * (modes ι)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by simp [h]
  have hz : gram X = 0 := (smul_eq_zero.mp e).resolve_left (mul_ne_zero hc hc)
  exact hne (Matrix.self_mul_conjTranspose_eq_zero.mp hz)

def spectrum (c : (ι → Ordering) → ℝ) (z : ι → ℝ) : ℂ :=
  ∑ o, (-(c o : ℂ) / 2) * ∏ i, 4 * affineSymbol (o i) (z i : ℂ)

omit [Fintype ι] [DecidableEq ι] in
private theorem modeValue_sample (z : ι → Option Bool) (i : ι) :
    ComparisonFourier.modeValue (z i) = (sample z i : ℂ) := by
  cases h : z i with
  | none => simp [h, ComparisonFourier.modeValue, sample, SpectralSupportRank.frequency]
  | some b =>
      cases b <;> simp [h, ComparisonFourier.modeValue, sample, SpectralSupportRank.frequency,
        SpectralSupportRank.sign]

theorem mode_compression_diagonal [Nonempty ι] (X : Matrix (Grid ι) β ℝ)
    (c : (ι → Ordering) → ℝ)
    (hd : distanceMatrix X =
      ∑ o, (c o : ℂ) • ComparisonFourier.tensor (fun i => rawFactor (o i))) :
    (modes ι)ᴴ * gram X * modes ι = Matrix.diagonal (fun z => spectrum c (sample z)) := by
  classical
  calc
    _ = ∑ o, (-(c o : ℂ) / 2) • ((modes ι)ᴴ *
        (projection ι * ComparisonFourier.tensor (fun i => rawFactor (o i)) * projection ι) *
          modes ι) := by
      simp only [gram_of_distanceMatrix, hd, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_div, neg_mul, div_mul_eq_mul_div, one_mul]
    _ = _ := by
      simp only [center_comparison_tensor, modes, ComparisonFourier.tensor_centeredModes_compression,
        modeValue_sample]
      ext i j
      by_cases h : i = j
      · subst j
        simp [spectrum, Matrix.sum_apply, Matrix.smul_apply]
      · simp [h, Matrix.sum_apply, Matrix.smul_apply]

private theorem affineSymbol_neg (o : Ordering) (z : ℝ) :
    affineSymbol o (-(z : ℂ)) = starRingEnd ℂ (affineSymbol o (z : ℂ)) := by
  cases o <;> simp [affineSymbol, Complex.conj_ofReal, map_div₀,
    Complex.conj_I, map_ofNat]

theorem spectrum_neg (c : (ι → Ordering) → ℝ) (z : ι → ℝ) :
    spectrum c (fun i => -z i) = starRingEnd ℂ (spectrum c z) := by
  simp [spectrum, map_sum, map_prod, map_mul, map_div₀, Complex.conj_ofReal, affineSymbol_neg, map_ofNat]

theorem spectrum_re_even (c : (ι → Ordering) → ℝ) (v : ι → Bool) :
    (spectrum c (corner (opposite v))).re = (spectrum c (corner v)).re := by
  have h : corner (opposite v) = fun i => -corner v i := by
    funext i
    cases hi : v i <;> norm_num [corner, opposite, SpectralSupportRank.sign, hi]
  rw [h, spectrum_neg]
  rfl

private def affineConst : Ordering → ℂ
  | .eq => 4
  | .lt | .gt => -2

private def affineCoeff : Ordering → ℂ
  | .eq => 0
  | .lt => 2 * Complex.I
  | .gt => -2 * Complex.I

private theorem four_mul_symbol (o : Ordering) (z : ℂ) :
    4 * affineSymbol o z = affineConst o + affineCoeff o * z := by
  cases o <;> simp [affineSymbol, affineConst, affineCoeff] <;> ring

theorem spectrum_re_interpolate (c : (ι → Ordering) → ℝ) (z : ι → ℝ) :
    (spectrum c z).re = interpolate (fun x => (spectrum c x).re) z := by
  rw [← SpectralSupportRank.interpolateComplex_re]
  apply congrArg Complex.re
  symm
  change SpectralSupportRank.interpolateComplex (fun x =>
    ∑ o, (-(c o : ℂ) / 2) * ∏ i, 4 * affineSymbol (o i) (x i : ℂ)) z = _
  unfold spectrum
  simp_rw [four_mul_symbol]
  exact SpectralSupportRank.interpolateComplex_sum_prod_affine _ _ _ _

/-- The rank certificate counts genuine centered directions, not constant
columns or Fourier modes outside the fully centered tensor product. -/
theorem centered_rank_lower_bound [Nonempty ι] (X : Matrix (Grid ι) β ℝ)
    (hcompare : ComparisonInvariant X) (hne : centeredArray X ≠ 0) :
    2 ^ (Fintype.card ι + 1) - 1 ≤ (centeredArray X).rank := by
  classical
  obtain ⟨c, hc⟩ := distanceMatrix_eq_comparison_sum X hcompare
  have hd := mode_compression_diagonal X c hc
  have hpsd : ((modes ι)ᴴ * gram X * modes ι).PosSemidef :=
    (gram_psd X).conjTranspose_mul_mul_same (modes ι)
  have hreal (z : ι → Option Bool) : spectrum c (sample z) = ((spectrum c (sample z)).re : ℂ) := by
    have h₀ : 0 ≤ ((modes ι)ᴴ * gram X * modes ι) z z := hpsd.diag_nonneg
    rw [hd, Matrix.diagonal_apply_eq] at h₀
    apply Complex.ext
    · simp
    · simpa using (Complex.nonneg_iff.mp h₀).2.symm
  rw [← gram_rank]
  apply SpectralSupportRank.matrix_rank_bound_of_psd_compression (gram X) (modes ι)
    (fun z => (spectrum c z).re) hpsd _ (fun z => spectrum_re_interpolate c (sample z))
    (spectrum_re_even c) (mode_compression_ne_zero X hne)
  rw [hd]
  congr 1
  exact funext hreal

def slice (X : Matrix (Grid ι) β ℝ) (T : Finset ι) (x : Grid ι) : Matrix (T → Axis) β ℝ :=
  fun y j => X (ProductVariance.slicePoint T x y) j

omit [Fintype ι] in
theorem slice_invariant (X : Matrix (Grid ι) β ℝ) (h : ComparisonInvariant X)
    (T : Finset ι) (x : Grid ι) : ComparisonInvariant (slice X T x) := by
  intro a b c d he
  apply h
  funext i
  by_cases hi : i ∈ T
  · simpa [comparison, ProductVariance.slicePoint, hi] using congrFun he ⟨i, hi⟩
  · simp [comparison, ProductVariance.slicePoint, hi]

private theorem center_eq_cast_real (i j : Axis) :
    ComparisonFourier.center i j = (ProductVariance.center i j : ℂ) := by
  rw [ComparisonFourier.center_apply]
  by_cases h : i = j <;>
    norm_num [ProductVariance.center, ProductVariance.average, Matrix.one_apply, h]

/-- A separated comparison-invariant array in the Euclidean unit ball
requires exponentially many coordinates at the supplied interaction order. -/
theorem comparison_grid_dimension (X : Matrix (Grid ι) β ℝ) (hcompare : ComparisonInvariant X)
    {g : ℝ} {t : ℕ} (ht : 0 < t)
    (hsize : ((t - 1 : ℕ) : ℝ) < 3 * Fintype.card ι * g / 8)
    (hball : ∀ x, (∑ j, (X x j) ^ 2) ≤ 1)
    (hgap : ∀ x y, x ≠ y → g ≤ squaredDistance X x y) :
    2 ^ (t + 1) - 1 ≤ Fintype.card β := by
  classical
  obtain ⟨T, j, x, hT, hne⟩ := ProductVariance.exists_four_slice_of_gap X ht hsize hball hgap
  have hcnt : Fintype.card T = t := by simpa using hT
  let _ : Nonempty T := Fintype.card_pos_iff.mp (hcnt ▸ ht)
  let X' := slice X T x
  have hY : centeredArray X' ≠ 0 := by
    intro hz
    have he := congrArg (fun A : Matrix (T → Axis) β ℂ => A (fun i => x i) j) hz
    apply hne
    apply Complex.ofReal_eq_zero.mp
    simpa only [centeredArray, projection, complexArray, Matrix.mul_apply, Matrix.map_apply,
      Matrix.zero_apply, ComparisonFourier.tensor, center_eq_cast_real, X', slice,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod] using he
  have hr := centered_rank_lower_bound X' (slice_invariant X hcompare T x) hY
  rw [hcnt] at hr
  exact hr.trans (Matrix.rank_le_card_width _)

/-- Inner-product-space form of the grid bound. Only the grid distances
need to be comparison invariant; the array need not come from an action
on the whole ambient space. -/
theorem comparison_grid_finrank [Nonempty ι] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (E : Grid ι → V) {s : ℝ} (hs : 0 < s)
    (he : ∀ ⦃x y u v⦄, comparison x y = comparison u v → dist (E x) (E y) = dist (E u) (E v))
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hgap : ∀ x y, x ≠ y → s ≤ dist (E x) (E y)) :
    2 ^ (⌈3 * (Fintype.card ι : ℝ) * s ^ 2 / 8⌉₊ + 1) - 1 ≤ Module.finrank ℝ V := by
  let e := (stdOrthonormalBasis ℝ V).repr
  let X : Matrix (Grid ι) (Fin (Module.finrank ℝ V)) ℝ := fun x j => e (E x) j
  have hd (x y : Grid ι) : squaredDistance X x y = dist (E x) (E y) ^ 2 := by
    rw [← e.dist_map (E x) (E y), EuclideanSpace.dist_sq_eq]
    simp [squaredDistance, X, Real.dist_eq, sq_abs]
  have hcmp : ComparisonInvariant X := by
    intro x y u v h
    simpa only [hd] using congrArg (fun d : ℝ => d ^ 2) (he h)
  have hnorm (x : Grid ι) : (∑ j, (X x j) ^ 2) ≤ 1 := by
    have hb := hball x
    change (∑ j, (e (E x) j) ^ 2) ≤ 1
    rw [← EuclideanSpace.real_norm_sq_eq, e.norm_map]
    nlinarith [norm_nonneg (E x)]
  have hseparated (x y : Grid ι) (h : x ≠ y) : s ^ 2 ≤ squaredDistance X x y := by
    rw [hd]
    have hxy := hgap x y h
    nlinarith
  let a : ℝ := 3 * (Fintype.card ι : ℝ) * s ^ 2 / 8
  have hp : 0 < a := by
    have hi : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  have ht : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr hp
  have hsize : (((⌈a⌉₊ - 1 : ℕ) : ℝ)) < a := ((Nat.ceil_eq_iff ht.ne').mp rfl).1
  simpa only [Fintype.card_fin] using comparison_grid_dimension X hcmp ht hsize hnorm hseparated

end

end WitnessGeometry.ComparisonGramRank
