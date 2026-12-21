import ComposableWitnessGeometry.QuantitativeProductVariance
import WitnessGeometry.ComparisonGramRank

/-!
# Quantitative energy on a literal product slice

Interaction energy is first passed to the larger projection that centers the
same coordinates.  That projection energy then decomposes exactly over the
literal assignments of the untouched coordinates.
-/

namespace ComposableWitnessGeometry.QuantitativeCenteredSlice

open Matrix
open WitnessGeometry.ProductVariance
open scoped BigOperators

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype β]

def centeredSliceValue (F : (ι → Fin 4) → β → ℝ)
    (T : Finset ι) (outside : ι → Fin 4) (y : T → Fin 4) (j : β) : ℝ :=
  (partialCenter (Finset.univ : Finset T) *ᵥ
    (fun z : T → Fin 4 => F (slicePoint T outside z) j)) y

def centeredSliceEnergy (F : (ι → Fin 4) → β → ℝ)
    (T : Finset ι) (outside : ι → Fin 4) : ℝ :=
  ∑ j, ∑ y : T → Fin 4, (centeredSliceValue F T outside y j) ^ 2

def outsideBase (T : Finset ι) (outside : {i // i ∉ T} → Fin 4) : ι → Fin 4 :=
  fun i => if h : i ∈ T then 0 else outside ⟨i, h⟩

theorem partialCenter_mul (T : Finset ι) :
    (partialCenter T : Kernel (ι → Fin 4)) * partialCenter T = partialCenter T := by
  change tensor (fun i => if i ∈ T then center else 1) *
    tensor (fun i => if i ∈ T then center else 1) =
      tensor (fun i => if i ∈ T then center else 1)
  rw [tensor_mul]
  congr 1
  funext i
  by_cases hi : i ∈ T <;> simp [hi, center_mul_center]

theorem partialCenter_transpose (T : Finset ι) :
    (partialCenter T : Kernel (ι → Fin 4))ᵀ = partialCenter T := by
  change (tensor (fun i => if i ∈ T then center else 1))ᵀ =
    tensor (fun i => if i ∈ T then center else 1)
  rw [tensor_transpose]
  congr 1
  funext i
  by_cases hi : i ∈ T <;> simp [hi]

theorem partialCenter_energy (F : (ι → Fin 4) → β → ℝ) (T : Finset ι) :
    energy F (partialCenter T) =
      ∑ j, ∑ x, ((partialCenter T *ᵥ (F · j)) x) ^ 2 := by
  unfold energy
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← partialCenter_mul T, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, partialCenter_transpose]
  simp only [dotProduct, pow_two]

theorem energy_partialCenter_expand (F : (ι → Fin 4) → β → ℝ) (T : Finset ι) :
    energy F (partialCenter T) =
      ∑ S : Finset ι, if T ⊆ S then energy F (interaction S) else 0 := by
  conv_lhs => rw [← Matrix.one_mul (partialCenter T), ← interaction_complete,
    Finset.sum_mul, energy_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : T ⊆ S <;> simp [interaction_mul_partialCenter, h, energy]

theorem interaction_energy_le_partialCenter_energy
    (F : (ι → Fin 4) → β → ℝ) (T : Finset ι) :
    energy F (interaction T) ≤ energy F (partialCenter T) := by
  rw [energy_partialCenter_expand]
  have hnonneg (S : Finset ι) : 0 ≤ energy F (interaction S) := by
    rw [interaction_energy]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hmem : T ∈ (Finset.univ : Finset (Finset ι)) := Finset.mem_univ _
  have hsum := Finset.single_le_sum
    (s := (Finset.univ : Finset (Finset ι)))
    (f := fun S => if T ⊆ S then energy F (interaction S) else 0)
    (fun S _ => by split_ifs with h <;> [exact hnonneg S; positivity]) hmem
  simpa using hsum

omit [Fintype β] in
private theorem partialCenter_value_eq_centeredSliceValue
    (F : (ι → Fin 4) → β → ℝ) (T : Finset ι)
    (outside : {i // i ∉ T} → Fin 4) (y : T → Fin 4) (j : β) :
    (partialCenter T *ᵥ (F · j)) (slicePoint T (outsideBase T outside) y) =
      centeredSliceValue F T (outsideBase T outside) y j := by
  classical
  rw [partialCenter_apply_eq_slice T]
  unfold centeredSliceValue
  simp only [partialCenter, tensor, Finset.mem_univ, if_true, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro z _
  have hpoint : slicePoint T (slicePoint T (outsideBase T outside) y) z =
      slicePoint T (outsideBase T outside) z := by
    funext i
    by_cases hi : i ∈ T <;> simp [slicePoint, hi]
  simp only [hpoint]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp [slicePoint, i.property]

theorem partialCenter_energy_eq_slice_sum
    (F : (ι → Fin 4) → β → ℝ) (T : Finset ι) :
    ∑ j, ∑ x, ((partialCenter T *ᵥ (F · j)) x) ^ 2 =
      ∑ outside : {i // i ∉ T} → Fin 4,
        centeredSliceEnergy F T (outsideBase T outside) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ T)
    (fun _ => Fin 4)
  calc
    _ = ∑ pair : (T → Fin 4) × ({i // i ∉ T} → Fin 4),
          ∑ j, ((partialCenter T *ᵥ (F · j)) (e.symm pair)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv e _ _ ?_
      intro x
      rw [e.symm_apply_apply]
    _ = ∑ outside : {i // i ∉ T} → Fin 4,
          ∑ y : T → Fin 4, ∑ j,
            ((partialCenter T *ᵥ (F · j))
              (e.symm (y, outside))) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ outside : {i // i ∉ T} → Fin 4,
          centeredSliceEnergy F T (outsideBase T outside) := by
      apply Finset.sum_congr rfl
      intro outside _
      unfold centeredSliceEnergy
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro y _
      have he : e.symm (y, outside) = slicePoint T (outsideBase T outside) y := by
        funext i
        by_cases hi : i ∈ T <;> simp [e, Equiv.piEquivPiSubtypeProd, outsideBase, slicePoint, hi]
      rw [he, partialCenter_value_eq_centeredSliceValue]

/-- Passing to a literal slice preserves the interaction threshold per point.
The explicit factor `4^T.card` converts it back to an unnormalised sum. -/
theorem exists_centered_slice_of_interaction
    (F : (ι → Fin 4) → β → ℝ) (T : Finset ι) (v : ℝ)
    (hmass : (Fintype.card (ι → Fin 4) : ℝ) * v ≤ energy F (interaction T)) :
    ∃ outside : ι → Fin 4, (4 : ℝ) ^ T.card * v ≤ centeredSliceEnergy F T outside := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ T) (fun _ => Fin 4)
  have hcard : Fintype.card (ι → Fin 4) =
      Fintype.card ({i // i ∉ T} → Fin 4) * 4 ^ T.card := by
    calc
      _ = Fintype.card ((T → Fin 4) × ({i // i ∉ T} → Fin 4)) :=
        Fintype.card_congr e
      _ = _ := by simp [mul_comm]
  have htotal := hmass.trans (interaction_energy_le_partialCenter_energy F T)
  rw [partialCenter_energy, partialCenter_energy_eq_slice_sum, hcard] at htotal
  push_cast at htotal
  have hsum :
      (∑ _ : {i // i ∉ T} → Fin 4, ((4 : ℝ) ^ T.card * v)) ≤
        ∑ outside : {i // i ∉ T} → Fin 4, centeredSliceEnergy F T (outsideBase T outside) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using htotal
  obtain ⟨outside, _, houtside⟩ :=
    Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨outsideBase T outside, houtside⟩

/-- A separated unit-ball array has a fully centered literal slice of at least
the requested order with the same per-point lower bound as its interaction. -/
theorem exists_quantitative_centered_slice_of_gap [Nonempty ι]
    (F : (ι → Fin 4) → β → ℝ) (g : ℝ) (order : ℕ)
    (horder : 0 < order)
    (hsize : ((order - 1 : ℕ) : ℝ) < 3 * Fintype.card ι * g / 8)
    (hball : ∀ x, (∑ j, (F x j) ^ 2) ≤ 1)
    (hgap : ∀ x y, x ≠ y → g ≤ ∑ j, (F x j - F y j) ^ 2) :
    ∃ (T : Finset ι) (outside : ι → Fin 4), order ≤ T.card ∧
      (4 : ℝ) ^ T.card *
        ((3 * Fintype.card ι * g / 8 - ((order - 1 : ℕ) : ℝ)) /
          ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι)) ≤ centeredSliceEnergy F T outside := by
  obtain ⟨T, hT, hmass⟩ :=
    QuantitativeProductVariance.exists_high_order_interaction_of_gap F g order horder hsize hball hgap
  rw [mul_div_assoc] at hmass
  obtain ⟨outside, henergy⟩ := exists_centered_slice_of_interaction F T _ hmass
  exact ⟨T, outside, hT, henergy⟩

omit [Fintype ι] in
/-- The real slice projection and XLIX's complex centered array use the
same four-point kernel. -/
theorem centeredSliceEnergy_eq_centeredArray
    (F : (ι → Fin 4) → β → ℝ) (T : Finset ι) (outside : ι → Fin 4) :
    centeredSliceEnergy F T outside =
      ∑ x : T → Fin 4, ∑ j : β,
        Complex.normSq (WitnessGeometry.ComparisonGramRank.centeredArray
          (fun y j => F (slicePoint T outside y) j : Matrix (T → Fin 4) β ℝ) x j) := by
  classical
  have hcenter (x y : Fin 4) :
      WitnessGeometry.ComparisonFourier.center x y = (center x y : ℂ) := by
    by_cases h : x = y <;>
      norm_num [WitnessGeometry.ComparisonFourier.center_apply, center, average, Matrix.one_apply, h]
  unfold centeredSliceEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  have hentry : WitnessGeometry.ComparisonGramRank.centeredArray
      (fun y j => F (slicePoint T outside y) j : Matrix (T → Fin 4) β ℝ) x j =
        (centeredSliceValue F T outside x j : ℂ) := by
    simp only [WitnessGeometry.ComparisonGramRank.centeredArray,
      WitnessGeometry.ComparisonGramRank.projection, WitnessGeometry.ComparisonGramRank.complexArray,
      WitnessGeometry.ComparisonFourier.tensor, Matrix.mul_apply, hcenter,
      centeredSliceValue, partialCenter, tensor, Finset.mem_univ, if_true, Matrix.mulVec, dotProduct]
    push_cast
    rfl
  rw [hentry, Complex.normSq_ofReal]
  ring

end

end ComposableWitnessGeometry.QuantitativeCenteredSlice

#print axioms ComposableWitnessGeometry.QuantitativeCenteredSlice.exists_quantitative_centered_slice_of_gap
#print axioms ComposableWitnessGeometry.QuantitativeCenteredSlice.centeredSliceEnergy_eq_centeredArray
