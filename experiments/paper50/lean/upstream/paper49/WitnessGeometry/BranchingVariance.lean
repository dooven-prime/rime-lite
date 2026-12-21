import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Conditional variance for finite branching experiments in a real inner
product space. -/

namespace WitnessGeometry.BranchingVariance

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

def mean (weight : ι → ℝ) (X : ι → V) : V :=
  ∑ i, weight i • X i

def secondMoment (weight : ι → ℝ) (X : ι → V) : ℝ :=
  ∑ i, weight i * ‖X i‖ ^ 2

def variance (weight : ι → ℝ) (X : ι → V) : ℝ :=
  secondMoment weight X - ‖mean weight X‖ ^ 2

theorem variance_eq_pairwise (weight : ι → ℝ) (X : ι → V)
    (htotal : ∑ i, weight i = 1) :
    variance weight X = (∑ i, ∑ j, weight i * (weight j * ‖X i - X j‖ ^ 2)) / 2 := by
  have hinner : ‖mean weight X‖ ^ 2 =
      ∑ i, ∑ j, weight i * (weight j * inner ℝ (X i) (X j)) := by
    rw [← real_inner_self_eq_norm_sq, mean, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    simp only [real_inner_smul_right]
  have hleft : (∑ i, ∑ j, weight i * (weight j * ‖X i‖ ^ 2)) =
      secondMoment weight X := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, htotal, one_mul]
    rfl
  have hright : (∑ i, ∑ j, weight i * (weight j * ‖X j‖ ^ 2)) =
      secondMoment weight X := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, htotal, one_mul]
    rfl
  have hexpand (i j : ι) :
      weight i * (weight j * ‖X i - X j‖ ^ 2) =
        weight i * (weight j * ‖X i‖ ^ 2) + weight i * (weight j * ‖X j‖ ^ 2) -
          2 * (weight i * (weight j * inner ℝ (X i) (X j))) := by
    rw [norm_sub_sq_real]
    ring
  rw [variance, hinner]
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.mul_sum] at hleft hright
  rw [hleft, hright]
  ring

theorem variance_nonneg (weight : ι → ℝ) (X : ι → V) (htotal : ∑ i, weight i = 1)
    (hweight : ∀ i, 0 ≤ weight i) : 0 ≤ variance weight X := by
  rw [variance_eq_pairwise weight X htotal]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hweight i) (mul_nonneg (hweight j) (sq_nonneg _))) (by norm_num)

theorem variance_le_one (weight : ι → ℝ) (X : ι → V) (htotal : ∑ i, weight i = 1)
    (hweight : ∀ i, 0 ≤ weight i) (hball : ∀ i, ‖X i‖ ≤ 1) :
    variance weight X ≤ 1 := by
  have h : secondMoment weight X ≤ 1 := by
    rw [← htotal]
    apply Finset.sum_le_sum
    intro i _
    have hs : ‖X i‖ ^ 2 ≤ 1 := by nlinarith [hball i, norm_nonneg (X i)]
    simpa using mul_le_mul_of_nonneg_left hs (hweight i)
  exact (sub_le_self _ (sq_nonneg _)).trans h

/-- The contraction only needs to hold on pairs from the given parent. -/
theorem variance_le_of_pairwise {X Y : ι → V} (weight : ι → ℝ)
    (htotal : ∑ i, weight i = 1) (hweight : ∀ i, 0 ≤ weight i)
    (h : ∀ i j, dist (Y i) (Y j) ≤ dist (X i) (X j)) :
    variance weight Y ≤ variance weight X := by
  rw [variance_eq_pairwise weight Y htotal, variance_eq_pairwise weight X htotal]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hs := (sq_le_sq₀ (dist_nonneg (x := Y i) (y := Y j)) dist_nonneg).mpr (h i j)
  rw [dist_eq_norm, dist_eq_norm] at hs
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (hweight j)) (hweight i)

/-- Total conditional variance for a finite family of children. Each child
can have its own support and conditional weights. -/
theorem variance_sigma {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ι → ℝ) (q : ∀ i, κ i → ℝ) (X : ∀ i, κ i → V) :
    variance (fun a : Sigma κ => p a.1 * q a.1 a.2) (fun a => X a.1 a.2) =
      (∑ i, p i * variance (q i) (X i)) + variance p (fun i => mean (q i) (X i)) := by
  have hm : mean (fun a : Sigma κ => p a.1 * q a.1 a.2) (fun a => X a.1 a.2) =
        mean p (fun i => mean (q i) (X i)) := by
    unfold mean
    rw [Fintype.sum_sigma]
    simp only [mul_smul, Finset.smul_sum]
  have he : secondMoment (fun a : Sigma κ => p a.1 * q a.1 a.2) (fun a => X a.1 a.2) =
        ∑ i, p i * secondMoment (q i) (X i) := by
    unfold secondMoment
    rw [Fintype.sum_sigma]
    simp only [Finset.mul_sum, mul_assoc]
  unfold variance
  rw [hm, he]
  simp only [secondMoment, mul_sub, Finset.sum_sub_distrib]
  ring

/-- After a common contraction in a parent, refinement into children
charges the variance of their means to the parent budget. -/
theorem between_child_variance_le_drop {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ι → ℝ) (q : ∀ i, κ i → ℝ) (before after : ∀ i, κ i → V)
    (hp : ∑ i, p i = 1) (hq : ∀ i, ∑ j, q i j = 1)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i j, 0 ≤ q i j)
    (hcontract : ∀ x y : Sigma κ, dist (after x.1 x.2) (after y.1 y.2) ≤
      dist (before x.1 x.2) (before y.1 y.2)) :
    variance p (fun i => mean (q i) (after i)) ≤
      variance (fun x : Sigma κ => p x.1 * q x.1 x.2) (fun x => before x.1 x.2) -
        ∑ i, p i * variance (q i) (after i) := by
  have htotal : (∑ x : Sigma κ, p x.1 * q x.1 x.2) = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, hq, mul_one]
    exact hp
  have h := variance_le_of_pairwise _ htotal (fun x => mul_nonneg (hp0 _) (hq0 _ _)) hcontract
  rw [variance_sigma] at h
  linarith only [h]

def uniform (ι : Type*) [Fintype ι] (_ : ι) : ℝ := (Fintype.card ι : ℝ)⁻¹

private theorem uniform_nonneg (i : ι) : 0 ≤ uniform ι i := by
  unfold uniform
  positivity

private theorem sum_uniform [Nonempty ι] : ∑ i, uniform ι i = 1 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, nsmul_eq_mul, hc]

abbrev Bits (m : ℕ) := Fin m → Bool

private theorem mean_bits_succ {m : ℕ} (X : Bits (m + 1) → V) :
    mean (uniform (Bits (m + 1))) X =
      (1 / 2 : ℝ) • (mean (uniform (Bits m)) (fun x => X (Fin.cons false x)) +
        mean (uniform (Bits m)) (fun x => X (Fin.cons true x))) := by
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  have hc : (Fintype.card (Bits (m + 1)) : ℝ) = 2 * Fintype.card (Bits m) := by
    simp [Bits, pow_succ, Nat.mul_comm]
  unfold mean uniform
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [hc, smul_add]
  simp only [Finset.smul_sum, smul_smul, mul_inv_rev, mul_comm, one_div]
  exact add_comm _ _

omit [InnerProductSpace ℝ V] in
private theorem secondMoment_bits_succ {m : ℕ} (X : Bits (m + 1) → V) :
    secondMoment (uniform (Bits (m + 1))) X =
      (secondMoment (uniform (Bits m)) (fun x => X (Fin.cons false x)) +
        secondMoment (uniform (Bits m)) (fun x => X (Fin.cons true x))) / 2 := by
  have h := mean_bits_succ (fun x => ‖X x‖ ^ 2)
  simpa [secondMoment, mean, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

theorem variance_bits_succ {m : ℕ} (X : Bits (m + 1) → V) :
    let child (b : Bool) (x : Bits m) := X (Fin.cons b x)
    variance (uniform (Bits (m + 1))) X =
      (variance (uniform (Bits m)) (child false) + variance (uniform (Bits m)) (child true)) / 2 +
        dist (mean (uniform (Bits m)) (child false)) (mean (uniform (Bits m)) (child true)) ^ 2 / 4 := by
  dsimp only
  rw [variance, secondMoment_bits_succ, mean_bits_succ]
  simp only [variance, dist_eq_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_pow]
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- A finite branching experiment on fair bits. The operation in each
parent contracts its own point family, and its two child means have the
required separation. -/
def FairExperiment (separation : ℝ) : (m : ℕ) → (Bits m → V) → Prop
  | 0, _ => True
  | m + 1, X => ∃ Y : Bits (m + 1) → V,
      (∀ x y, dist (Y x) (Y y) ≤ dist (X x) (X y)) ∧
      separation ≤ dist (mean (uniform (Bits m)) (fun x => Y (Fin.cons false x)))
        (mean (uniform (Bits m)) (fun x => Y (Fin.cons true x))) ∧
      ∀ b, FairExperiment separation m (fun x => Y (Fin.cons b x))

theorem FairExperiment.variance_budget {separation : ℝ} (hs : 0 ≤ separation)
    {m : ℕ} {X : Bits m → V} (h : FairExperiment separation m X) :
    (m : ℝ) * separation ^ 2 / 4 ≤ variance (uniform (Bits m)) X := by
  induction m with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_div]
      exact variance_nonneg _ _ sum_uniform uniform_nonneg
  | succ m ih =>
      obtain ⟨Y, hcontract, hdist, hchild⟩ := h
      have hc := variance_le_of_pairwise _ sum_uniform uniform_nonneg hcontract
      rw [variance_bits_succ] at hc
      have h0 := ih (hchild false)
      have h1 := ih (hchild true)
      have hsep := (sq_le_sq₀ hs dist_nonneg).mpr hdist
      push_cast
      linarith

theorem FairExperiment.margin_budget {separation : ℝ} (hs : 0 ≤ separation)
    {m : ℕ} {X : Bits m → V} (h : FairExperiment separation m X)
    (hball : ∀ x, ‖X x‖ ≤ 1) : (m : ℝ) * separation ^ 2 ≤ 4 := by
  have hv := h.variance_budget hs
  have hb := variance_le_one _ _ sum_uniform uniform_nonneg hball
  linarith

/-- A linear readout plus a constant takes a conditional mean to the common
output value whenever the output is constant throughout the child. -/
theorem affine_mean_of_constant {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Nonempty ι] (A : V →L[ℝ] U) (b value : U) (X : ι → V)
    (h : ∀ i, A (X i) + b = value) :
    A (mean (uniform ι) X) + b = value := by
  have he (i : ι) : A (X i) = value - b := eq_sub_of_add_eq (h i)
  simp only [mean, map_sum, map_smul, he, ← Finset.sum_smul, sum_uniform, one_smul]
  abel

end

end WitnessGeometry.BranchingVariance
