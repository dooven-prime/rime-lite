import ActualGrid.ActualRelaxedDimension
import ActualComparisonGrid
import ActualGrid.LeftGeneratorFactor
import WitnessGeometry.ComparisonGramRank

/-!
# Approximate comparison invariance for the actual circular-history grid

A joint code-point contract applies one entire common right suffix as a single
summary input.  Forward and return common words therefore bound the squared
distance variation by `8 * epsilon`, independently of their raw lengths.
-/

namespace ComposableWitnessGeometry.ActualRelaxedComparisonGrid

open ComposableWitnessGeometry.ActualFactorialContexts
open ComposableWitnessGeometry.ActualRelaxedDimension
open ComposableWitnessGeometry.RelaxedJointDimension
open WitnessGeometry.ActualComparisonGrid
open HistoryContextAlgebra

noncomputable section

variable {n d k : ℕ} [NeZero n]

private theorem squared_distance_le_four
    {X : Type*} (E : X → EuclideanSpace ℝ (Fin d))
    (hball : ∀ x, ‖E x‖ ≤ 1) (x y : X) :
    dist (E x) (E y) ^ 2 ≤ 4 := by
  have hdist : dist (E x) (E y) ≤ 2 := by
    rw [dist_eq_norm]
    calc
      ‖E x - E y‖ ≤ ‖E x‖ + ‖E y‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hball x) (hball y)
      _ = 2 := by norm_num
  have hnonneg : 0 ≤ dist (E x) (E y) := dist_nonneg
  nlinarith

private theorem one_plus_epsilon_sq_scale
    (epsilon a b : ℝ) (hepsilon : 0 ≤ epsilon)
    (hforward : b ≤ (1 + epsilon) ^ 2 * a)
    (hbackward : a ≤ (1 + epsilon) ^ 2 * b)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (haball : a ≤ 4) (hbbal : b ≤ 4) :
    |a - b| ≤ 8 * epsilon := by
  let L2 := (1 + epsilon) ^ 2
  have hL2 : 1 ≤ L2 := by dsimp [L2]; nlinarith
  have hL2pos : 0 < L2 := lt_of_lt_of_le (by norm_num) hL2
  have hcoef : 0 ≤ 1 - 1 / L2 := by
    have hinv : 1 / L2 ≤ 1 := by
      simpa using (one_div_le_one_div_of_le (by norm_num) hL2)
    linarith
  have hratio : 4 - 4 / L2 ≤ 8 * epsilon := by
    dsimp [L2]
    have hden : 0 < (1 + epsilon) ^ 2 := by positivity
    have hpoly : 4 * ((1 + epsilon) ^ 2 - 1) ≤
        8 * epsilon * (1 + epsilon) ^ 2 := by nlinarith [sq_nonneg epsilon]
    field_simp
    nlinarith
  rcases le_total a b with hab | hba
  · have hdiv : b / L2 ≤ a := (div_le_iff₀ hL2pos).2 (by simpa [L2, mul_comm] using hforward)
    have hstep : b - a ≤ b - b / L2 := by linarith
    calc
      |a - b| = b - a := by rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
      _ ≤ b - b / L2 := hstep
      _ = b * (1 - 1 / L2) := by ring
      _ ≤ 4 * (1 - 1 / L2) := mul_le_mul_of_nonneg_right hbbal hcoef
      _ = 4 - 4 / L2 := by ring
      _ ≤ 8 * epsilon := hratio
  · have hdiv : a / L2 ≤ b := (div_le_iff₀ hL2pos).2 (by simpa [L2, mul_comm] using hbackward)
    have hstep : a - b ≤ a - a / L2 := by linarith
    calc
      |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hba)
      _ ≤ a - a / L2 := hstep
      _ = a * (1 - 1 / L2) := by ring
      _ ≤ 4 * (1 - 1 / L2) := mul_le_mul_of_nonneg_right haball hcoef
      _ = 4 - 4 / L2 := by ring
      _ ≤ 8 * epsilon := hratio

private theorem wordSummary_append (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (u v : Word) :
    actualMul F hn (wordSummary F u) (wordSummary F v) =
      wordSummary F (u ++ v) := by
  apply Subtype.ext
  change (minimize (summarize F u)).mul (minimize (summarize F v)) =
    minimize (summarize F (u ++ v))
  rw [minimize_summarize_append F u v (by omega)]

/-- Common actual right contexts bound the variation in a comparison class
using uniform control of complete right summaries alone. -/
theorem actual_comparison_distance_variation_of_right
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d))
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hcontract : ∀ x x' y,
        dist (E (actualMul F hn x y)) (E (actualMul F hn x' y)) ^ 2 ≤
          (1 + epsilon) ^ 2 * dist (E x) (E x') ^ 2)
    (room : 4 * k ≤ n) (hn3 : 3 ≤ n)
    {label : ZMod n → Fin k} {L : Log n}
    (G : ActualGrid F room label L)
    {x y x' y' : WitnessGeometry.ComparisonGramRank.Grid (Fin k)}
    (hcmp : WitnessGeometry.ComparisonGramRank.comparison x y =
      WitnessGeometry.ComparisonGramRank.comparison x' y') :
    |dist (E (G.state x)) (E (G.state y)) ^ 2 -
      dist (E (G.state x')) (E (G.state y')) ^ 2| ≤ 8 * epsilon := by
  obtain ⟨w, _, _, hwx, hwy⟩ := G.common_word hn3 hcmp
  obtain ⟨v, _, _, hvx, hvy⟩ := G.common_word hn3 hcmp.symm
  have hforward :
      dist (E (G.state x')) (E (G.state y')) ^ 2 ≤
        (1 + epsilon) ^ 2 * dist (E (G.state x)) (E (G.state y)) ^ 2 := by
    have h' := hcontract (G.state x) (G.state y)
      (wordSummary F w)
    have hstatex : G.state x = wordSummary F (G.word x) := rfl
    have hstatey : G.state y = wordSummary F (G.word y) := rfl
    have hwx' : wordSummary F (G.word x ++ w) = G.state x' := hwx
    have hwy' : wordSummary F (G.word y ++ w) = G.state y' := hwy
    rw [hstatex, hstatey, wordSummary_append, wordSummary_append, hwx', hwy'] at h'
    simpa [WitnessGeometry.ActualComparisonGrid.ActualGrid.state,
      WitnessGeometry.ActualComparisonGrid.actualWord, wordSummary] using h'
  have hbackward :
      dist (E (G.state x)) (E (G.state y)) ^ 2 ≤
        (1 + epsilon) ^ 2 * dist (E (G.state x')) (E (G.state y')) ^ 2 := by
    have h' := hcontract (G.state x') (G.state y')
      (wordSummary F v)
    have hstatex : G.state x' = wordSummary F (G.word x') := rfl
    have hstatey : G.state y' = wordSummary F (G.word y') := rfl
    have hvx' : wordSummary F (G.word x' ++ v) = G.state x := hvx
    have hvy' : wordSummary F (G.word y' ++ v) = G.state y := hvy
    rw [hstatex, hstatey, wordSummary_append, wordSummary_append, hvx', hvy'] at h'
    simpa [WitnessGeometry.ActualComparisonGrid.ActualGrid.state,
      WitnessGeometry.ActualComparisonGrid.actualWord, wordSummary] using h'
  apply one_plus_epsilon_sq_scale epsilon
    (dist (E (G.state x)) (E (G.state y)) ^ 2)
    (dist (E (G.state x')) (E (G.state y')) ^ 2) hepsilon hforward hbackward
  · positivity
  · positivity
  · exact squared_distance_le_four E hball _ _
  · exact squared_distance_le_four E hball _ _

theorem actual_comparison_distance_variation
    (F : Finset (ZMod n)) (hn : 3 ≤ n) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (E : ActualMinimalSummary F → EuclideanSpace ℝ (Fin d))
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hcontract : ∀ x x' y y',
        dist (E (actualMul F hn x y)) (E (actualMul F hn x' y')) ^ 2 ≤
          (1 + epsilon) ^ 2 * (dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2))
    (room : 4 * k ≤ n) (hn3 : 3 ≤ n)
    {label : ZMod n → Fin k} {L : Log n}
    (G : ActualGrid F room label L)
    {x y x' y' : WitnessGeometry.ComparisonGramRank.Grid (Fin k)}
    (hcmp : WitnessGeometry.ComparisonGramRank.comparison x y =
      WitnessGeometry.ComparisonGramRank.comparison x' y') :
    |dist (E (G.state x)) (E (G.state y)) ^ 2 -
      dist (E (G.state x')) (E (G.state y')) ^ 2| ≤ 8 * epsilon := by
  apply actual_comparison_distance_variation_of_right F hn epsilon hepsilon E hball
    _ room hn3 G hcmp
  intro a b c
  simpa using hcontract a b c c

end

end ComposableWitnessGeometry.ActualRelaxedComparisonGrid
