import WitnessGeometry.ComparisonGramRank
import ComposableWitnessGeometry.FourierQuadraticError

/-!
# Ideal comparison matrices on the unnormalised Fourier modes

The comparison matrix used by a robust perturbation argument need not be the
distance matrix of an actual Euclidean array.  This file therefore extracts
the purely linear Fourier statement from XLIX: an arbitrary real coefficient
function on comparison patterns gives a diagonal mode compression.

The matrices are deliberately left unnormalised.  XLIX's `modes` already
contains the four-point Fourier columns, so no square roots or inverse powers
of `4 ^ card ι` enter this interface.
-/

namespace ComposableWitnessGeometry.ApproximateComparisonFourier

open Matrix
open WitnessGeometry.ComparisonFourier
open WitnessGeometry.ComparisonGramRank
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The canonical two points used to witness a comparison pattern. -/
def canonicalLeft (o : Ordering) : Axis :=
  match o with
  | .lt => 0
  | .eq => 0
  | .gt => 1

def canonicalRight (o : Ordering) : Axis :=
  match o with
  | .lt => 1
  | .eq => 0
  | .gt => 0

theorem compare_canonicalLeftRight (o : Ordering) :
    compare (canonicalLeft o) (canonicalRight o) = o := by
  cases o <;> decide

def reverseOrdering : Ordering → Ordering
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

def canonicalLeftGrid (o : ι → Ordering) : Grid ι :=
  fun i => canonicalLeft (o i)

def canonicalRightGrid (o : ι → Ordering) : Grid ι :=
  fun i => canonicalRight (o i)

omit [Fintype ι] [DecidableEq ι] in
theorem comparison_canonicalLeftRight (o : ι → Ordering) :
    comparison (canonicalLeftGrid o) (canonicalRightGrid o) = o := by
  funext i
  exact compare_canonicalLeftRight (o i)

omit [Fintype ι] [DecidableEq ι] in
theorem canonical_reverse_pattern (o : ι → Ordering) :
    comparison (canonicalRightGrid o) (canonicalLeftGrid o) = fun i => reverseOrdering (o i) := by
  funext i
  cases h : o i <;>
    simp [comparison, canonicalLeftGrid, canonicalRightGrid, canonicalLeft,
      canonicalRight, reverseOrdering, h] <;> decide

/-- A comparison-pattern matrix with arbitrary real pattern coefficients. -/
def comparisonMatrix (c : (ι → Ordering) → ℝ) :
    Matrix (Grid ι) (Grid ι) ℂ :=
    ∑ o, (c o : ℂ) • WitnessGeometry.ComparisonFourier.tensor
      (fun i => rawFactor (o i))

/-- The unnormalised centered comparison Gram expression. -/
def comparisonGram (c : (ι → Ordering) → ℝ) :
    Matrix (Grid ι) (Grid ι) ℂ :=
  (-1 / 2 : ℂ) • (projection ι * comparisonMatrix c * projection ι)

omit [DecidableEq ι] in
private theorem tensor_rawFactor_apply (o : ι → Ordering) (x y : Grid ι) :
    WitnessGeometry.ComparisonFourier.tensor (fun i => rawFactor (o i)) x y =
      if comparison x y = o then 1 else 0 := by
  classical
  by_cases h : comparison x y = o
  · subst o
    simp [WitnessGeometry.ComparisonFourier.tensor, rawFactor, comparison]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, comparison x y i ≠ o i := by
      simpa [funext_iff] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Every comparison-pattern coefficient matrix has its coefficient as the
corresponding grid entry. -/
theorem comparisonMatrix_apply (c : (ι → Ordering) → ℝ) (x y : Grid ι) :
    comparisonMatrix c x y = (c (comparison x y) : ℂ) := by
  classical
  simp only [comparisonMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensor_rawFactor_apply]
  simp [Finset.sum_ite_eq, Finset.mem_univ]

/-- The canonical comparison coefficient obtained by evaluating a distance
function on the representatives `(0,1)`, `(0,0)`, or `(1,0)`. -/
def canonicalCoefficient (d : Grid ι → Grid ι → ℝ) (o : ι → Ordering) : ℝ :=
  d (canonicalLeftGrid o) (canonicalRightGrid o)

def canonicalComparisonDistanceMatrix (d : Grid ι → Grid ι → ℝ) :
    Matrix (Grid ι) (Grid ι) ℂ :=
  fun x y => (canonicalCoefficient d (comparison x y) : ℂ)

theorem comparisonMatrix_canonicalCoefficient (d : Grid ι → Grid ι → ℝ) :
    comparisonMatrix (canonicalCoefficient d) = canonicalComparisonDistanceMatrix d := by
  ext x y
  simp [canonicalComparisonDistanceMatrix, comparisonMatrix_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem canonicalLeftGrid_reverse (o : ι → Ordering) :
    canonicalLeftGrid (fun i => reverseOrdering (o i)) = canonicalRightGrid o := by
  funext i
  cases h : o i <;> simp [canonicalLeftGrid, canonicalRightGrid, reverseOrdering,
    canonicalLeft, canonicalRight, h]

omit [Fintype ι] [DecidableEq ι] in
theorem canonicalRightGrid_reverse (o : ι → Ordering) :
    canonicalRightGrid (fun i => reverseOrdering (o i)) = canonicalLeftGrid o := by
  funext i
  cases h : o i <;> simp [canonicalLeftGrid, canonicalRightGrid, reverseOrdering,
    canonicalLeft, canonicalRight, h]

omit [Fintype ι] [DecidableEq ι] in
theorem canonicalCoefficient_reverse (d : Grid ι → Grid ι → ℝ)
    (hsymmetric : ∀ x y, d x y = d y x) (o : ι → Ordering) :
    canonicalCoefficient d (fun i => reverseOrdering (o i)) = canonicalCoefficient d o := by
  unfold canonicalCoefficient
  rw [canonicalLeftGrid_reverse, canonicalRightGrid_reverse]
  exact hsymmetric _ _

omit [Fintype ι] [DecidableEq ι] in
/-- A uniform variation bound within each comparison class controls the
distance to its canonical representative. -/
theorem canonical_comparison_error_of_pattern_variation
    (d : Grid ι → Grid ι → ℝ) (epsilon : ℝ)
    (hvariation : ∀ x y u v, comparison x y = comparison u v →
      |d x y - d u v| ≤ 8 * epsilon) :
    ∀ x y, |d x y - canonicalCoefficient d (comparison x y)| ≤ 8 * epsilon := by
  intro x y
  have hcmp : comparison x y =
      comparison (canonicalLeftGrid (comparison x y))
        (canonicalRightGrid (comparison x y)) := by
    rw [comparison_canonicalLeftRight]
  simpa [canonicalCoefficient] using
    hvariation x y (canonicalLeftGrid (comparison x y))
      (canonicalRightGrid (comparison x y)) hcmp

/-- An abstract patternwise error of `8 epsilon` becomes an entrywise error
of `4 epsilon` after the Gram factor `-1/2`. -/
theorem half_entrywise_error_of_pattern_error
    (d : Grid ι → Grid ι → ℝ) (c : (ι → Ordering) → ℝ) (epsilon : ℝ)
    (herror : ∀ x y, |d x y - c (comparison x y)| ≤ 8 * epsilon) :
    ∀ x y, ‖(-1 / 2 : ℂ) * ((d x y : ℂ) - comparisonMatrix c x y)‖ ≤ 4 * epsilon := by
  intro x y
  rw [comparisonMatrix_apply]
  have hentry : ‖(d x y : ℂ) - (c (comparison x y) : ℂ)‖ ≤ 8 * epsilon := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact herror x y
  calc
    ‖(-1 / 2 : ℂ) * ((d x y : ℂ) - (c (comparison x y) : ℂ))‖ =
        (1 / 2 : ℝ) * ‖(d x y : ℂ) - (c (comparison x y) : ℂ)‖ := by
          rw [norm_mul]
          norm_num
    _ ≤ (1 / 2 : ℝ) * (8 * epsilon) :=
      mul_le_mul_of_nonneg_left hentry (by norm_num)
    _ = 4 * epsilon := by ring

/-- The projected unnormalised Fourier columns retain Gram matrix `4^r I`.
This is the compression scale used directly in the quadratic error bound. -/
theorem projectedModes_adjoint_mul :
    (projection ι * modes ι)ᴴ * (projection ι * modes ι) =
      ((4 : ℂ) ^ Fintype.card ι) • (1 : Matrix (ι → Option Bool) (ι → Option Bool) ℂ) := by
  classical
  have hp : projection ι * projection ι = projection ι :=
    WitnessGeometry.ComparisonFourier.tensor_center_idempotent
  have hph : (projection ι)ᴴ = projection ι :=
    WitnessGeometry.ComparisonFourier.tensor_center_adjoint
  have hpu : projection ι * (projection ι * modes ι) = projection ι * modes ι := by
    rw [← Matrix.mul_assoc, hp]
  calc
    (projection ι * modes ι)ᴴ * (projection ι * modes ι) =
        (modes ι)ᴴ * projection ι * modes ι := by
      rw [Matrix.conjTranspose_mul, hph]
      calc
        (modes ι)ᴴ * projection ι * (projection ι * modes ι) =
            (modes ι)ᴴ * (projection ι * (projection ι * modes ι)) := by
          rw [Matrix.mul_assoc]
        _ = (modes ι)ᴴ * (projection ι * modes ι) := by rw [hpu]
        _ = (modes ι)ᴴ * projection ι * modes ι := by rw [← Matrix.mul_assoc]
    _ = ((4 : ℂ) ^ Fintype.card ι) •
        (1 : Matrix (ι → Option Bool) (ι → Option Bool) ℂ) := by
      have h := WitnessGeometry.ComparisonFourier.tensor_centeredModes_compression
        (fun _ : ι => Ordering.eq)
      calc
        (modes ι)ᴴ * projection ι * modes ι =
            Matrix.diagonal (fun _ : ι → Option Bool => (4 : ℂ) ^ Fintype.card ι) := by
          simpa [modes, projection, WitnessGeometry.ComparisonFourier.factor,
            WitnessGeometry.ComparisonFourier.affineSymbol] using h
        _ = ((4 : ℂ) ^ Fintype.card ι) •
            (1 : Matrix (ι → Option Bool) (ι → Option Bool) ℂ) := by
          ext x y
          by_cases hxy : x = y
          · subst y
            simp [Matrix.diagonal, Matrix.smul_apply]
          · simp [Matrix.diagonal, hxy, Matrix.smul_apply]

def projectedModes (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Grid ι) (ι → Option Bool) ℂ :=
  projection ι * modes ι

def complexDistanceMatrix (d : Grid ι → Grid ι → ℝ) :
    Matrix (Grid ι) (Grid ι) ℂ :=
  fun x y => (d x y : ℂ)

def halfPatternErrorMatrix (d : Grid ι → Grid ι → ℝ)
    (c : (ι → Ordering) → ℝ) : Matrix (Grid ι) (Grid ι) ℂ :=
  (-1 / 2 : ℂ) • (complexDistanceMatrix d - comparisonMatrix c)

/-- Two-sided comparison error `8 epsilon` yields compressed real-part error
`4 epsilon M^2` on the unnormalised Fourier columns, where `M = 4^r`. -/
theorem robust_comparison_quadratic_error
    (d : Grid ι → Grid ι → ℝ) (c : (ι → Ordering) → ℝ) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (herror : ∀ x y, |d x y - c (comparison x y)| ≤ 8 * epsilon)
    (z : (ι → Option Bool) → ℂ) :
    |((star z) ⬝ᵥ (((projectedModes ι)ᴴ *
        halfPatternErrorMatrix d c * (projectedModes ι)) *ᵥ z)).re| ≤
      4 * epsilon * ((4 : ℝ) ^ Fintype.card ι) ^ 2 *
        ∑ j, Complex.normSq (z j) := by
  classical
  let M : ℝ := (4 : ℝ) ^ Fintype.card ι
  have hcardNat : Fintype.card (Grid ι) = 4 ^ Fintype.card ι := by
    simp [Grid]
  have hcard : (Fintype.card (Grid ι) : ℝ) = M := by
    dsimp [M]
    exact_mod_cast hcardNat
  have horth : (projectedModes ι)ᴴ * projectedModes ι =
      (M : ℂ) • (1 : Matrix (ι → Option Bool) (ι → Option Bool) ℂ) := by
    change (projection ι * modes ι)ᴴ * (projection ι * modes ι) = _
    rw [projectedModes_adjoint_mul]
    congr 1
    simp [M, Complex.ofReal_pow]
  have hentry : ∀ x y, ‖halfPatternErrorMatrix d c x y‖ ≤ 4 * epsilon := by
    intro x y
    have hh := half_entrywise_error_of_pattern_error d c epsilon herror x y
    simpa [halfPatternErrorMatrix, complexDistanceMatrix, Matrix.smul_apply,
      smul_eq_mul] using hh
  exact FourierQuadraticError.compressed_quadratic_form_error_of_entrywise
    (halfPatternErrorMatrix d c) (projectedModes ι) z M (4 * epsilon)
    (by positivity) hcard horth hentry

/-- Patternwise distance variation implies the direct unnormalised Fourier
quadratic error for the canonical comparison matrix. -/
theorem robust_canonical_comparison_quadratic_error
    (d : Grid ι → Grid ι → ℝ) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hvariation : ∀ x y u v, comparison x y = comparison u v →
      |d x y - d u v| ≤ 8 * epsilon)
    (z : (ι → Option Bool) → ℂ) :
    |((star z) ⬝ᵥ (((projectedModes ι)ᴴ *
        halfPatternErrorMatrix d (canonicalCoefficient d) * (projectedModes ι)) *ᵥ z)).re| ≤
      4 * epsilon * ((4 : ℝ) ^ Fintype.card ι) ^ 2 *
        ∑ j, Complex.normSq (z j) := by
  apply robust_comparison_quadratic_error d (canonicalCoefficient d) epsilon
    hepsilon
  exact canonical_comparison_error_of_pattern_variation d epsilon hvariation

/-- XLIX's centered Gram can be expressed using the complex cast of its real
squared-distance matrix. -/
theorem gram_eq_centered_complex_distance
    [Nonempty ι] {β : Type*} [Fintype β]
    (X : Matrix (Grid ι) β ℝ) :
    WitnessGeometry.ComparisonGramRank.gram X =
      (-1 / 2 : ℂ) •
        (projection ι * complexDistanceMatrix
          (WitnessGeometry.ComparisonGramRank.squaredDistance X) * projection ι) := by
  have hd : WitnessGeometry.ComparisonGramRank.distanceMatrix X =
      complexDistanceMatrix (WitnessGeometry.ComparisonGramRank.squaredDistance X) := by
    ext x y
    rfl
  rw [WitnessGeometry.ComparisonGramRank.gram_of_distanceMatrix X, hd]

/-- The actual centered Gram compression minus the canonical comparison
compression is the projected half-distance-error compression. -/
theorem gram_compression_sub_comparison_eq_projected_error
    [Nonempty ι] {β : Type*} [Fintype β]
    (X : Matrix (Grid ι) β ℝ)
    (c : (ι → Ordering) → ℝ) :
    (modes ι)ᴴ * WitnessGeometry.ComparisonGramRank.gram X * modes ι -
        (modes ι)ᴴ * comparisonGram c * modes ι =
      (projectedModes ι)ᴴ *
        halfPatternErrorMatrix
          (WitnessGeometry.ComparisonGramRank.squaredDistance X) c *
        projectedModes ι := by
  classical
  have hprojection_adjoint : (projection ι)ᴴ = projection ι :=
    WitnessGeometry.ComparisonFourier.tensor_center_adjoint
  have hcenter :
      WitnessGeometry.ComparisonGramRank.gram X - comparisonGram c =
        (-1 / 2 : ℂ) •
          (projection ι *
            (complexDistanceMatrix
                (WitnessGeometry.ComparisonGramRank.squaredDistance X) -
              comparisonMatrix c) * projection ι) := by
    rw [gram_eq_centered_complex_distance X, comparisonGram]
    rw [← smul_sub]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul]
  calc
    _ = (modes ι)ᴴ *
        (WitnessGeometry.ComparisonGramRank.gram X - comparisonGram c) * modes ι := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = (-1 / 2 : ℂ) •
        ((modes ι)ᴴ *
          (projection ι *
            (complexDistanceMatrix
                (WitnessGeometry.ComparisonGramRank.squaredDistance X) -
              comparisonMatrix c) * projection ι) * modes ι) := by
      rw [hcenter]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    _ = (projectedModes ι)ᴴ *
        halfPatternErrorMatrix
          (WitnessGeometry.ComparisonGramRank.squaredDistance X) c *
        projectedModes ι := by
      rw [projectedModes, halfPatternErrorMatrix, Matrix.conjTranspose_mul,
        hprojection_adjoint]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- A patternwise distance variation bound controls the actual XLIX Gram
compression relative to the canonical comparison compression. -/
theorem gram_compression_canonical_error_of_pattern_variation
    [Nonempty ι] {β : Type*} [Fintype β]
    (X : Matrix (Grid ι) β ℝ) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hvariation : ∀ x y u v,
      comparison x y = comparison u v →
      |WitnessGeometry.ComparisonGramRank.squaredDistance X x y -
        WitnessGeometry.ComparisonGramRank.squaredDistance X u v| ≤ 8 * epsilon)
    (z : (ι → Option Bool) → ℂ) :
    |((star z) ⬝ᵥ
        (((modes ι)ᴴ * WitnessGeometry.ComparisonGramRank.gram X * modes ι -
          (modes ι)ᴴ * comparisonGram
            (canonicalCoefficient (WitnessGeometry.ComparisonGramRank.squaredDistance X)) *
            modes ι) *ᵥ z)).re| ≤
      4 * epsilon * ((4 : ℝ) ^ Fintype.card ι) ^ 2 *
        ∑ j, Complex.normSq (z j) := by
  have hbound := robust_canonical_comparison_quadratic_error
    (WitnessGeometry.ComparisonGramRank.squaredDistance X) epsilon hepsilon
    hvariation z
  rw [gram_compression_sub_comparison_eq_projected_error X
    (canonicalCoefficient (WitnessGeometry.ComparisonGramRank.squaredDistance X))]
  exact hbound

omit [Fintype ι] [DecidableEq ι] in
theorem modeValue_sample (z : ι → Option Bool) (i : ι) :
    WitnessGeometry.ComparisonFourier.modeValue (z i) =
      (WitnessGeometry.SpectralSupportRank.sample z i : ℂ) := by
  cases h : z i with
  | none =>
      simp [h, WitnessGeometry.ComparisonFourier.modeValue,
        WitnessGeometry.SpectralSupportRank.sample,
        WitnessGeometry.SpectralSupportRank.frequency]
  | some b =>
      cases b <;>
        simp [h, WitnessGeometry.ComparisonFourier.modeValue,
          WitnessGeometry.SpectralSupportRank.sample,
          WitnessGeometry.SpectralSupportRank.frequency,
          WitnessGeometry.SpectralSupportRank.sign]

/-- XLIX's mode diagonalisation for an arbitrary comparison matrix.  No
positive-semidefinite or Euclidean-realizability assumption is used. -/
theorem comparisonMatrix_mode_compression_diagonal
    (c : (ι → Ordering) → ℝ) [Nonempty ι] :
    (modes ι)ᴴ * comparisonGram c * modes ι =
      Matrix.diagonal (fun z => WitnessGeometry.ComparisonGramRank.spectrum c
        (WitnessGeometry.SpectralSupportRank.sample z)) := by
  classical
  calc
    (modes ι)ᴴ * comparisonGram c * modes ι =
        ∑ o, (-(c o : ℂ) / 2) •
          ((modes ι)ᴴ *
            (projection ι * WitnessGeometry.ComparisonFourier.tensor
              (fun i => rawFactor (o i)) *
              projection ι) * modes ι) := by
      simp only [comparisonGram, comparisonMatrix, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, smul_smul, neg_div,
        neg_mul, div_mul_eq_mul_div, one_mul]
    _ = Matrix.diagonal (fun z => WitnessGeometry.ComparisonGramRank.spectrum c
        (WitnessGeometry.SpectralSupportRank.sample z)) := by
      simp only [center_comparison_tensor, modes,
        WitnessGeometry.ComparisonFourier.tensor_centeredModes_compression]
      ext i j
      by_cases h : i = j
      · subst j
        simp [WitnessGeometry.ComparisonGramRank.spectrum, Matrix.sum_apply,
          Matrix.smul_apply, modeValue_sample]
      · simp [h, Matrix.sum_apply, Matrix.smul_apply]

end

end ComposableWitnessGeometry.ApproximateComparisonFourier

#print axioms
  ComposableWitnessGeometry.ApproximateComparisonFourier.comparisonMatrix_mode_compression_diagonal
#print axioms ComposableWitnessGeometry.ApproximateComparisonFourier.robust_comparison_quadratic_error
#print axioms ComposableWitnessGeometry.ApproximateComparisonFourier.canonical_comparison_error_of_pattern_variation
#print axioms ComposableWitnessGeometry.ApproximateComparisonFourier.robust_canonical_comparison_quadratic_error
#print axioms ComposableWitnessGeometry.ApproximateComparisonFourier.gram_compression_sub_comparison_eq_projected_error
