import WitnessGeometry.ProductVariance

/-!
# Existential high-order interaction from product variance

This wrapper keeps the order of the interaction existential.  A weighted
interaction-mass estimate produces one set of at least the requested order
with a quantitative energy lower bound, without requiring a literal slice at
an exactly prescribed cardinality.
-/

namespace ComposableWitnessGeometry.QuantitativeProductVariance

open scoped BigOperators

noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype β] [Nonempty ι]

omit [DecidableEq ι] in
private theorem exists_high_order_energy
    (e : Finset ι → ℝ) (budget weightedLower : ℝ) (order : ℕ)
    (henergy : ∀ S, 0 ≤ e S)
    (hbudget : (∑ S : Finset ι, e S) ≤ budget)
    (hweighted : weightedLower ≤ ∑ S : Finset ι, (S.card : ℝ) * e S)
    (horder : 0 < order)
    (hmass : 0 < weightedLower - ((order - 1 : ℕ) : ℝ) * budget) :
    ∃ S : Finset ι, order ≤ S.card ∧
      (weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
          ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι) ≤ e S := by
  classical
  let high : Finset (Finset ι) := Finset.univ.filter fun S => order ≤ S.card
  let low : Finset (Finset ι) := Finset.univ.filter fun S => ¬ order ≤ S.card
  have hsplit (f : Finset ι → ℝ) :
      (∑ S ∈ high, f S) + (∑ S ∈ low, f S) = ∑ S : Finset ι, f S := by
    simpa [high, low] using
      (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun S : Finset ι => order ≤ S.card) f)
  have hlowWeighted :
      (∑ S ∈ low, (S.card : ℝ) * e S) ≤
        ((order - 1 : ℕ) : ℝ) * budget := by
    calc
      (∑ S ∈ low, (S.card : ℝ) * e S) ≤
          ∑ S ∈ low, ((order - 1 : ℕ) : ℝ) * e S := by
        apply Finset.sum_le_sum
        intro S hS
        have hcard : S.card ≤ order - 1 := by
          have hnot := (Finset.mem_filter.mp hS).2
          omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (henergy S)
      _ = ((order - 1 : ℕ) : ℝ) * (∑ S ∈ low, e S) := by rw [Finset.mul_sum]
      _ ≤ ((order - 1 : ℕ) : ℝ) * budget := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (show low ⊆ Finset.univ by simp [low])
          (fun S _ _ => henergy S)).trans hbudget
  have hhighWeighted :
      weightedLower - ((order - 1 : ℕ) : ℝ) * budget ≤
        ∑ S ∈ high, (S.card : ℝ) * e S := by
    have htotal := hsplit (fun S => (S.card : ℝ) * e S)
    linarith [hweighted, hlowWeighted]
  have hhighEnergy :
      (weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
          (Fintype.card ι : ℝ) ≤ ∑ S ∈ high, e S := by
    have hcardBound :
        (∑ S ∈ high, (S.card : ℝ) * e S) ≤
          (Fintype.card ι : ℝ) * (∑ S ∈ high, e S) := by
      calc
        _ ≤ ∑ S ∈ high, (Fintype.card ι : ℝ) * e S := by
          apply Finset.sum_le_sum
          intro S hS
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ S)) (henergy S)
        _ = _ := by rw [Finset.mul_sum]
    have hcardPos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hhighWeighted' := hhighWeighted.trans (by simpa [mul_comm] using hcardBound)
    exact (div_le_iff₀ hcardPos).2 (by simpa [mul_comm] using hhighWeighted')
  have hcardSubsets : high.card ≤ 2 ^ Fintype.card ι := by
    calc
      high.card ≤ (Finset.univ : Finset (Finset ι)).card :=
        Finset.card_le_card (by simp [high])
      _ = 2 ^ Fintype.card ι := by simp
  have hthreshold : 0 <
      (weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
        ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι) := by
    apply div_pos hmass
    positivity
  by_contra! hnone
  have hhighNonempty : high.Nonempty := by
    by_contra h
    have hempty : high = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hempty] at hhighEnergy
    have hpositive := div_pos hmass (show (0 : ℝ) < Fintype.card ι by exact_mod_cast Fintype.card_pos)
    linarith
  have hsumlt : (∑ S ∈ high, e S) < (high.card : ℝ) *
      ((weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
        ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_lt_sum_of_nonempty hhighNonempty fun S hS =>
        hnone S (Finset.mem_filter.mp hS).2)
  have hsumlt' : (∑ S ∈ high, e S) <
      (weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
        (Fintype.card ι : ℝ) := by
    have hcardCast : (high.card : ℝ) ≤ (2 ^ Fintype.card ι : ℝ) := by
      exact_mod_cast hcardSubsets
    have hbound := mul_le_mul_of_nonneg_right hcardCast (le_of_lt hthreshold)
    have hcancel : (2 ^ Fintype.card ι : ℝ) *
        ((weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
          ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι)) =
          (weightedLower - ((order - 1 : ℕ) : ℝ) * budget) /
            (Fintype.card ι : ℝ) := by
      field_simp [show (Fintype.card ι : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]
    rw [hcancel] at hbound
    exact hsumlt.trans_le hbound
  have := le_trans hhighEnergy (le_of_lt hsumlt')
  linarith

/-- A separated four-point product in the unit ball has a high-order
interaction set with a quantitative mass lower bound.  The interaction order
is existential above `order`, while the mass is spread over at most `2^|ι|`
subsets. -/
theorem exists_high_order_interaction_of_gap
    (F : (ι → Fin 4) → β → ℝ) (g : ℝ) (order : ℕ)
    (horder : 0 < order)
    (hsize : ((order - 1 : ℕ) : ℝ) < 3 * Fintype.card ι * g / 8)
    (hball : ∀ x, (∑ j, (F x j) ^ 2) ≤ 1)
    (hgap : ∀ x y, x ≠ y → g ≤ ∑ j, (F x j - F y j) ^ 2) :
    ∃ S : Finset ι, order ≤ S.card ∧
      (Fintype.card (ι → Fin 4) : ℝ) *
          (3 * Fintype.card ι * g / 8 - ((order - 1 : ℕ) : ℝ)) /
          ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι) ≤
        WitnessGeometry.ProductVariance.energy F
          (WitnessGeometry.ProductVariance.interaction S) := by
  classical
  let N : ℝ := Fintype.card (ι → Fin 4)
  let energy := WitnessGeometry.ProductVariance.energy F
  have hbudget : (∑ S : Finset ι, energy (WitnessGeometry.ProductVariance.interaction S)) ≤ N := by
    calc
      (∑ S : Finset ι, energy (WitnessGeometry.ProductVariance.interaction S)) =
          ∑ x, ∑ j, (F x j) ^ 2 := WitnessGeometry.ProductVariance.energy_complete F
      _ ≤ ∑ x : ι → Fin 4, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hball x
      _ = N := by simp [N]
  have hweighted : N * (3 * Fintype.card ι * g / 8) ≤
      ∑ S : Finset ι, (S.card : ℝ) * energy (WitnessGeometry.ProductVariance.interaction S) := by
    rw [← WitnessGeometry.ProductVariance.total_influence]
    have hcoordinates : ∀ i : ι,
        N * (3 * g / 8) ≤
          WitnessGeometry.ProductVariance.energy F
            (WitnessGeometry.ProductVariance.partialCenter {i}) := by
      intro i
      have hcoord := WitnessGeometry.ProductVariance.coordinate_energy_of_gap F i g hgap
      convert hcoord using 1
      norm_num [N, Fintype.card_fin]
      ring
    calc
      N * (3 * Fintype.card ι * g / 8) =
          ∑ i : ι, N * (3 * g / 8) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i : ι, WitnessGeometry.ProductVariance.energy F
            (WitnessGeometry.ProductVariance.partialCenter {i}) :=
        Finset.sum_le_sum fun i _ => hcoordinates i
  have henergy_nonneg (S : Finset ι) : 0 ≤ energy (WitnessGeometry.ProductVariance.interaction S) := by
    change 0 ≤ WitnessGeometry.ProductVariance.energy F
      (WitnessGeometry.ProductVariance.interaction S)
    rw [WitnessGeometry.ProductVariance.interaction_energy]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hmass : 0 < N * (3 * Fintype.card ι * g / 8 - ((order - 1 : ℕ) : ℝ)) := by
    have hN : 0 < N := by
      change (0 : ℝ) < (Fintype.card (ι → Fin 4) : ℝ)
      exact_mod_cast Fintype.card_pos
    have hgapOrder := sub_pos.mpr hsize
    exact mul_pos hN hgapOrder
  have hmass' : 0 < N * (3 * Fintype.card ι * g / 8) -
      ((order - 1 : ℕ) : ℝ) * N := by
    convert hmass using 1
    ring
  obtain ⟨S, hSorder, hSenergy⟩ := exists_high_order_energy
    (fun S => energy (WitnessGeometry.ProductVariance.interaction S)) N
    (N * (3 * Fintype.card ι * g / 8)) order henergy_nonneg hbudget hweighted horder hmass'
  refine ⟨S, hSorder, ?_⟩
  change (N * (3 * Fintype.card ι * g / 8 - ((order - 1 : ℕ) : ℝ))) /
      ((Fintype.card ι : ℝ) * 2 ^ Fintype.card ι) ≤
    energy (WitnessGeometry.ProductVariance.interaction S)
  dsimp [N, energy] at hSenergy
  convert hSenergy using 1
  ring

end

end ComposableWitnessGeometry.QuantitativeProductVariance

#print axioms ComposableWitnessGeometry.QuantitativeProductVariance.exists_high_order_interaction_of_gap
