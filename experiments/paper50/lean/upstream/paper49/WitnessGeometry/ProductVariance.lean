import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Orthogonal interaction projections and a literal-slice witness on a finite
product with its uniform measure. Energies below are unnormalized sums. -/

namespace WitnessGeometry.ProductVariance

open Matrix
open scoped BigOperators

noncomputable section

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]

abbrev Kernel (X : Type*) := Matrix X X ℝ

def average : Kernel α := fun _ _ => (Fintype.card α : ℝ)⁻¹

def center : Kernel α := 1 - average

def tensor (K : ι → Kernel α) : Kernel (ι → α) := fun x y => ∏ i, K i (x i) (y i)

omit [DecidableEq α] [Nonempty α] in
theorem tensor_mul (A B : ι → Kernel α) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, tensor, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [DecidableEq ι] [Fintype α] [Nonempty α] in
theorem tensor_one : tensor (fun _ : ι => (1 : Kernel α)) = 1 := by
  ext x y
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp [tensor]
  · have he : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    obtain ⟨i, hi⟩ := he
    simpa [tensor, h] using
      (Finset.prod_eq_zero (Finset.mem_univ i) (f := fun j => (1 : Kernel α) (x j) (y j))
        (by simp [hi]))

omit [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α] in
theorem tensor_transpose (A : ι → Kernel α) :
    (tensor A)ᵀ = tensor (fun i => (A i)ᵀ) := rfl

omit [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α] in
theorem tensor_eq_zero {A : ι → Kernel α} {i : ι} (h : A i = 0) : tensor A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

omit [DecidableEq α] in
theorem average_mul_average : (average : Kernel α) * average = average := by
  ext i j
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [average, Matrix.mul_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem center_mul_center : (center : Kernel α) * center = center := by
  simp [center, Matrix.sub_mul, Matrix.mul_sub, average_mul_average]

theorem center_mul_average : (center : Kernel α) * average = 0 := by
  simp [center, Matrix.sub_mul, average_mul_average]

theorem average_mul_center : (average : Kernel α) * center = 0 := by
  simp [center, Matrix.mul_sub, average_mul_average]

omit [DecidableEq α] [Nonempty α] in
@[simp] theorem average_transpose : (average : Kernel α)ᵀ = average := rfl

omit [Nonempty α] in
@[simp] theorem center_transpose : (center : Kernel α)ᵀ = center := by
  simp [center]

def interaction (S : Finset ι) : Kernel (ι → α) :=
  tensor (fun i => if i ∈ S then center else average)

/-- Center selected coordinates and leave all others at their literal values. -/
def partialCenter (S : Finset ι) : Kernel (ι → α) :=
  tensor (fun i => if i ∈ S then center else 1)

omit [Nonempty α] in
theorem interaction_complete :
    (∑ S : Finset ι, (interaction S : Kernel (ι → α))) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, interaction, tensor]
  rw [← show (∏ i, (center (x i) (y i) + average (x i) (y i))) = _ from
    (Fintype.prod_add (fun i : ι => center (x i) (y i)) (fun i => average (x i) (y i))).trans
      (Finset.sum_congr rfl fun S _ => by
        let f (i : ι) := (if i ∈ S then center else average : Kernel α) (x i) (y i)
        change _ = ∏ i, f i
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S) f]
        congr 1
        · rw [show (Finset.univ.filter fun i : ι => i ∈ S) = S by ext i; simp]
          exact Finset.prod_congr rfl fun i hi => by simp [f, hi]
        · rw [show (Finset.univ.filter fun i : ι => i ∉ S) = Sᶜ by ext i; simp]
          exact Finset.prod_congr rfl fun i hi => by simp [f, Finset.mem_compl.mp hi])]
  simp only [center, Matrix.sub_apply, sub_add_cancel]
  exact congrFun (congrFun (tensor_one (ι := ι) (α := α)) x) y

omit [Nonempty α] in
theorem interaction_transpose (S : Finset ι) :
    (interaction S : Kernel (ι → α))ᵀ = interaction S := by
  rw [interaction, tensor_transpose]
  congr 1
  funext i
  split <;> simp

theorem interaction_mul (S T : Finset ι) :
    (interaction S : Kernel (ι → α)) * interaction T =
      if S = T then interaction S else 0 := by
  by_cases h : S = T
  · subst T
    simp only [ite_true, interaction, tensor_mul]
    congr 1
    funext i
    split <;> simp [center_mul_center, average_mul_average, *]
  · rw [if_neg h, interaction, interaction, tensor_mul]
    have hm : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra! hn
      apply h
      ext i
      have hn' := hn i
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all
    obtain ⟨i, hi | hi⟩ := hm <;>
      exact tensor_eq_zero (i := i) (by simp [hi.1, hi.2, center_mul_average, average_mul_center])

theorem interaction_mul_partialCenter (S T : Finset ι) :
    (interaction S : Kernel (ι → α)) * partialCenter T =
      if T ⊆ S then interaction S else 0 := by
  by_cases h : T ⊆ S
  · rw [if_pos h, interaction, partialCenter, tensor_mul]
    congr 1
    funext i
    by_cases hi : i ∈ T
    · simp [hi, h hi, center_mul_center]
    · simp [hi]
  · rw [if_neg h, interaction, partialCenter, tensor_mul]
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp h
    exact tensor_eq_zero (i := i) (by simp [hi, hni, average_mul_center])

def energy (F : (ι → α) → β → ℝ) (K : Kernel (ι → α)) : ℝ :=
  ∑ j, dotProduct (F · j) (K *ᵥ (F · j))

omit [DecidableEq α] [Nonempty α] in
theorem energy_sum {κ : Type*} (F : (ι → α) → β → ℝ)
    (s : Finset κ) (K : κ → Kernel (ι → α)) :
    energy F (∑ a ∈ s, K a) = ∑ a ∈ s, energy F (K a) := by
  classical
  unfold energy
  simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ι → α))) (t := s)]
  rw [Finset.sum_comm]

theorem interaction_energy (F : (ι → α) → β → ℝ) (S : Finset ι) :
    energy F (interaction S) =
      ∑ j, ∑ x, ((interaction S *ᵥ (F · j)) x) ^ 2 := by
  unfold energy
  apply Finset.sum_congr rfl
  intro j _
  have hm : (interaction S : Kernel (ι → α)) * interaction S = interaction S := by
    simp [interaction_mul]
  conv_lhs => rw [← hm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, interaction_transpose]
  simp only [dotProduct, pow_two]

omit [Nonempty α] in
theorem energy_complete (F : (ι → α) → β → ℝ) :
    (∑ S : Finset ι, energy F (interaction S)) = ∑ x, ∑ j, (F x j) ^ 2 := by
  rw [← energy_sum, interaction_complete]
  simp only [energy, Matrix.one_mulVec, dotProduct, pow_two]
  exact Finset.sum_comm

theorem coordinate_energy (F : (ι → α) → β → ℝ) (i : ι) :
    energy F (partialCenter {i}) = ∑ S : Finset ι, if i ∈ S then energy F (interaction S) else 0 := by
  conv_lhs => rw [← Matrix.one_mul (partialCenter {i}), ← interaction_complete, Finset.sum_mul,
    energy_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [interaction_mul_partialCenter]
  by_cases h : i ∈ S
  · rw [if_pos (Finset.singleton_subset_iff.mpr h), if_pos h]
  · rw [if_neg (fun e => h (Finset.singleton_subset_iff.mp e)), if_neg h]
    simp [energy]

/-- The first moment of interaction order is the sum of coordinate influences. -/
theorem total_influence (F : (ι → α) → β → ℝ) :
    (∑ i, energy F (partialCenter {i})) =
      ∑ S : Finset ι, (S.card : ℝ) * energy F (interaction S) := by
  simp_rw [coordinate_energy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- A budget on total energy and a lower bound on influence produce a
nonzero projection that centers exactly the chosen coordinates. -/
theorem exists_partialCenter_ne_zero (F : (ι → α) → β → ℝ) {t : ℕ}
    (ht : 0 < t)
    (hball : (∑ x, ∑ j, (F x j) ^ 2) ≤ Fintype.card (ι → α))
    (hinf : ((t - 1 : ℕ) : ℝ) * Fintype.card (ι → α) <
      ∑ i, energy F (partialCenter {i})) :
    ∃ T : Finset ι, T.card = t ∧ ∃ j x, (partialCenter T *ᵥ (F · j)) x ≠ 0 := by
  classical
  rw [total_influence] at hinf
  have hpos (S : Finset ι) : 0 ≤ energy F (interaction S) := by
    rw [interaction_energy]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  obtain ⟨S, hS, hne⟩ : ∃ S : Finset ι, t ≤ S.card ∧ energy F (interaction S) ≠ 0 := by
    by_contra! h
    apply (not_lt_of_ge _ hinf)
    calc
      (∑ S : Finset ι, (S.card : ℝ) * energy F (interaction S)) ≤
          ∑ S : Finset ι, ((t - 1 : ℕ) : ℝ) * energy F (interaction S) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hs : t ≤ S.card
        · simp [h S hs]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ t - 1 by omega)) (hpos S)
      _ ≤ _ := by
        rw [← Finset.mul_sum, energy_complete]
        exact mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _)
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  refine ⟨T, hT, ?_⟩
  by_contra! h
  apply hne
  rw [interaction_energy]
  have hproj (j : β) : partialCenter T *ᵥ (F · j) = 0 := funext (h j)
  have hfocus (j : β) : interaction S *ᵥ (F · j) = 0 := by
    have hprod := interaction_mul_partialCenter (α := α) S T
    rw [if_pos hTS] at hprod
    rw [← hprod, ← Matrix.mulVec_mulVec, hproj, Matrix.mulVec_zero]
  simp [hfocus]

def coordinateMean (i : ι) : Kernel (ι → α) :=
  tensor (fun j => if j = i then average else 1)

omit [Nonempty α] in
theorem partialCenter_singleton (i : ι) :
    (partialCenter {i} : Kernel (ι → α)) = 1 - coordinateMean i := by
  ext x y
  rw [← tensor_one (ι := ι) (α := α)]
  simp only [partialCenter, coordinateMean, tensor, Matrix.sub_apply, Finset.mem_singleton]
  let f (j : ι) := (1 : Kernel α) (x j) (y j)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hr (K : Kernel α) :
      (∏ j ∈ Finset.univ.erase i, (if j = i then K else 1) (x j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, f j := by
    exact Finset.prod_congr rfl fun j hj => by simp [f, (Finset.mem_erase.mp hj).1]
  rw [hr center, hr average]
  simp only [if_pos rfl, if_true, center, Matrix.sub_apply, f]
  ring

omit [Nonempty α] in
theorem coordinateMean_nonneg (i : ι) (x y : ι → α) : 0 ≤ coordinateMean i x y := by
  apply Finset.prod_nonneg
  intro j _
  by_cases hj : j = i <;> simp [hj, average, Matrix.one_apply, apply_ite]

omit [Nonempty α] in
theorem coordinateMean_transpose (i : ι) :
    (coordinateMean i : Kernel (ι → α))ᵀ = coordinateMean i := by
  rw [coordinateMean, tensor_transpose]
  congr 1
  funext j
  split <;> simp

theorem coordinateMean_row_sum (i : ι) (x : ι → α) : (∑ y, coordinateMean i x y) = 1 := by
  unfold coordinateMean tensor
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro j _
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hj : j = i
  · simp [hj, average, nsmul_eq_mul, hc]
  · simp [hj, Matrix.one_apply]

omit [Nonempty α] in
theorem coordinateMean_diag (i : ι) (x : ι → α) :
    coordinateMean i x x = (Fintype.card α : ℝ)⁻¹ := by
  unfold coordinateMean tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hp : (∏ j ∈ Finset.univ.erase i, (if j = i then average else (1 : Kernel α)) (x j) (x j)) = 1 := by
    exact Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hp, mul_one]
  simp [average]

private theorem symmetric_energy {X : Type*} [Fintype X] [DecidableEq X]
    (A : Kernel X) (f : X → ℝ) (hsym : Aᵀ = A) (hrow : ∀ x, (∑ y, A x y) = 1) :
    2 * dotProduct f ((1 - A) *ᵥ f) = ∑ x, ∑ y, A x y * (f x - f y) ^ 2 := by
  have hcol (y : X) : ∑ x, A x y = 1 := by
    change (∑ x, Aᵀ y x) = 1
    rw [hsym]
    exact hrow y
  have h1 : (∑ x, ∑ y, A x y * f x ^ 2) = ∑ x, f x ^ 2 := by
    simp_rw [← Finset.sum_mul, hrow, one_mul]
  have h2 : (∑ x, ∑ y, A x y * f y ^ 2) = ∑ x, f x ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
  have h3 : (∑ x, ∑ y, 2 * (f x * (A x y * f y))) = 2 * dotProduct f (A *ᵥ f) := by
    simp only [dotProduct, Matrix.mulVec, ← Finset.mul_sum]
  calc
    _ = 2 * ((∑ x, f x ^ 2) - dotProduct f (A *ᵥ f)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      simp only [dotProduct, pow_two]
    _ = _ := by
      simp_rw [show ∀ x y, A x y * (f x - f y) ^ 2 =
        (A x y * f x ^ 2 + A x y * f y ^ 2) - 2 * (f x * (A x y * f y)) from
          fun x y => by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h1, h2, h3]
      ring

/-- Single-coordinate influence for a separated array in the uniform product. -/
theorem coordinate_energy_of_gap (F : (ι → α) → β → ℝ) (i : ι) (g : ℝ)
    (hgap : ∀ x y, x ≠ y → g ≤ ∑ j, (F x j - F y j) ^ 2) :
    (Fintype.card (ι → α) : ℝ) * ((1 - (Fintype.card α : ℝ)⁻¹) * g / 2) ≤
      energy F (partialCenter {i}) := by
  let A : Kernel (ι → α) := coordinateMean i
  have hid : 2 * energy F (partialCenter {i}) =
      ∑ x, ∑ y, A x y * ∑ j, (F x j - F y j) ^ 2 := by
    have hs (j : β) : 2 * dotProduct (F · j) ((1 - A) *ᵥ (F · j)) =
        ∑ x, ∑ y, A x y * (F x j - F y j) ^ 2 :=
      symmetric_energy A _ (coordinateMean_transpose i) (coordinateMean_row_sum i)
    rw [partialCenter_singleton, energy, Finset.mul_sum]
    change (∑ j, 2 * dotProduct (F · j) ((1 - A) *ᵥ (F · j))) = _
    simp_rw [hs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hrow (x : ι → α) : ∑ y, (if x = y then 0 else A x y) = 1 - (Fintype.card α : ℝ)⁻¹ := by
    rw [show (∑ y, if x = y then 0 else A x y) = ∑ y, if x ≠ y then A x y else 0 from
      Finset.sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]]
    rw [← Finset.sum_filter]
    have hd := Finset.sum_erase_add (s := Finset.univ) (f := A x) (Finset.mem_univ x)
    have hdiag : A x x = (Fintype.card α : ℝ)⁻¹ := coordinateMean_diag i x
    have hsum : ∑ y, A x y = 1 := coordinateMean_row_sum i x
    rw [hdiag, hsum] at hd
    rw [show (Finset.univ.filter fun y => ¬ x = y) = Finset.univ.erase x by ext y; simp [eq_comm]]
    linarith
  have hle : (∑ x, ∑ y, (if x = y then 0 else A x y) * g) ≤
      ∑ x, ∑ y, A x y * ∑ j, (F x j - F y j) ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    by_cases h : x = y
    · subst y
      simp
    · simpa only [if_neg h] using mul_le_mul_of_nonneg_left (hgap x y h) (coordinateMean_nonneg i x y)
  simp_rw [← Finset.sum_mul, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  linarith

def slicePoint (T : Finset ι) (x : ι → α) (y : T → α) (i : ι) : α :=
  if hi : i ∈ T then y ⟨i, hi⟩ else x i

omit [Nonempty α] in
/-- Coordinates outside the chosen set are fixed, not averaged. -/
theorem partialCenter_apply_eq_slice (T : Finset ι) (x : ι → α) (f : (ι → α) → ℝ) :
    (partialCenter T *ᵥ f) x =
      ∑ y : T → α, (∏ i : T, center (x i) (y i)) * f (slicePoint T x y) := by
  classical
  have hkernel (y : ι → α) : partialCenter T x y =
      if ∀ i, i ∉ T → x i = y i then ∏ i : T, center (x i) (y i) else 0 := by
    unfold partialCenter tensor
    by_cases h : ∀ i, i ∉ T → x i = y i
    · have hp : (∏ i : T, center (x i) (y i)) = ∏ i ∈ T, center (x i) (y i) :=
        (Finset.prod_subtype T (fun _ => Iff.rfl) (fun i => center (x i) (y i))).symm
      rw [if_pos h, hp]
      calc
        _ = ∏ i, if i ∈ T then center (x i) (y i) else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ T <;> simp [hi, Matrix.one_apply, h]
        _ = _ := by
          rw [← Finset.prod_filter]
          simp
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hxy⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hxy])
  simp only [Matrix.mulVec, dotProduct, hkernel, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun y _ => slicePoint T x y) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [slicePoint, hi]⟩
  · intro a _ b _ hab
    funext i
    simpa [slicePoint, i.property] using congrFun hab i.val
  · intro y hy
    refine ⟨fun i : T => y i, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i ∈ T
    · simp [slicePoint, hi]
    · simp [slicePoint, hi, (Finset.mem_filter.mp hy).2 i hi]
  · intro y _
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp [slicePoint, i.property]

/-- A four-point product with squared gap at least `g` has a nonzero
fully centered literal `t`-coordinate slice when `t - 1 < 3 |ι| g / 8`. -/
theorem exists_four_slice_of_gap (F : (ι → Fin 4) → β → ℝ) {g : ℝ} {t : ℕ}
    (ht : 0 < t) (hsize : ((t - 1 : ℕ) : ℝ) < 3 * Fintype.card ι * g / 8)
    (hball : ∀ x, (∑ j, (F x j) ^ 2) ≤ 1)
    (hgap : ∀ x y, x ≠ y → g ≤ ∑ j, (F x j - F y j) ^ 2) :
    ∃ (T : Finset ι) (j : β) (x : ι → Fin 4), T.card = t ∧
      (∑ y : T → Fin 4, (∏ i : T, center (x i) (y i)) * F (slicePoint T x y) j) ≠ 0 := by
  have hn : (0 : ℝ) < Fintype.card (ι → Fin 4) := by exact_mod_cast Fintype.card_pos
  have hb : (∑ x, ∑ j, (F x j) ^ 2) ≤ Fintype.card (ι → Fin 4) := by
    simpa using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hball x)
  have hw : (Fintype.card (ι → Fin 4) : ℝ) * (3 * Fintype.card ι * g / 8) ≤
      ∑ i, energy F (partialCenter {i}) := by
    calc
      _ = (Fintype.card ι : ℝ) *
          ((Fintype.card (ι → Fin 4) : ℝ) * ((1 - (4 : ℝ)⁻¹) * g / 2)) := by ring
      _ ≤ _ := by
        simpa only [Fintype.card_fin, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          using Finset.sum_le_sum (s := (Finset.univ : Finset ι))
            (fun i _ => coordinate_energy_of_gap F i g hgap)
  have hi := lt_of_lt_of_le (mul_lt_mul_of_pos_left hsize hn) hw
  rw [mul_comm (Fintype.card (ι → Fin 4) : ℝ) (((t - 1 : ℕ) : ℝ))] at hi
  obtain ⟨T, hT, j, x, h⟩ := exists_partialCenter_ne_zero F ht hb hi
  exact ⟨T, j, x, hT, by rwa [partialCenter_apply_eq_slice] at h⟩

end

end WitnessGeometry.ProductVariance
