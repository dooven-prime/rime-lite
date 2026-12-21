import ActualComparisonGrid
import WitnessGeometry.ComparisonGramRank
import WitnessGeometry.FiniteEuclideanPacking
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring

/-! Instantiation of the reusable comparison Gram and packing bounds on the
frozen actual history quotient. -/

namespace WitnessGeometry.DynamicalLowerBound

open HistoryContextAlgebra ActualComparisonGrid ComparisonGramRank
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {n : ℕ} [NeZero n] {β : Type*} [Fintype β]

/-- Dimension of every exact nonexpansive realization of the actual
complete-log quotient in the Euclidean unit ball. -/
theorem actual_exponential_dimension (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s)
    (E : ActualMinimalSummary F → EuclideanSpace ℝ β)
    (he : ActualGrid.RightNonexpansive F E)
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hgap : ∀ x y, x ≠ y → s ≤ dist (E x) (E y)) :
    2 ^ (⌈3 * ((n / 4 : ℕ) : ℝ) * s ^ 2 / 8⌉₊ + 1) - 1 ≤ Fintype.card β := by
  classical
  obtain ⟨_, _, G, hG⟩ := exists_floor_comparison_grid F hn
  let _ : Nonempty (Fin (n / 4)) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin, finrank_euclideanSpace] using
    comparison_grid_finrank (fun x => E (G.state x)) hs
      (fun _ _ _ _ h => G.distance_eq_of_comparison (by omega) E he h)
      (fun x => hball (G.state x))
      (fun x y h => hgap (G.state x) (G.state y) (fun e => h (hG e)))

private def terminalState (F : Finset (ZMod n)) (a : ActualTerminalLogs F) :
    ActualMinimalSummary F := ⟨.terminal a.1, by
      obtain ⟨w, hw, hc⟩ := a.2
      exact ⟨w, by simp [minimize, hc, hw]⟩⟩

private theorem terminalState_injective (F : Finset (ZMod n)) :
    Function.Injective (terminalState F) := by
  intro a b h
  exact Subtype.ext (MinimalSummary.terminal.inj (congrArg Subtype.val h))

private theorem terminalState_eq_word (F : Finset (ZMod n)) (a : ActualTerminalLogs F)
    (w : Word) (hw : (summarize F w).history = a.1)
    (hc : IsConstant (summarize F w).position) :
    terminalState F a = actualWord F w := by
  apply Subtype.ext
  change MinimalSummary.terminal a.1 = minimize (summarize F w)
  simp [minimize, hc, hw]

private theorem projection_dist_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] (x y : V) (h : x - y ∈ W) :
    dist (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact W.norm_orthogonalProjectionOnto_apply h

/-- The two terms of the XLIX lower bound. Terminal codes are packed in
their direction space; the comparison grid keeps its distances in the
orthogonal complement of that same space. -/
theorem actual_additive_dimension (F : Finset (ZMod n)) (hn : 8 ≤ n)
    (s : ℝ) (hs : 0 < s)
    (E : ActualMinimalSummary F → EuclideanSpace ℝ β)
    (he : ActualGrid.RightNonexpansive F E)
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (hgap : ∀ x y, x ≠ y → s ≤ dist (E x) (E y)) :
    ⌈Real.log (n.factorial : ℝ) / Real.log (1 + 2 / s)⌉₊ +
      (2 ^ (⌈3 * ((n / 4 : ℕ) : ℝ) * s ^ 2 / 8⌉₊ + 1) - 1) ≤ Fintype.card β := by
  classical
  obtain ⟨_, _, G, hG⟩ := exists_floor_comparison_grid F hn
  let _ : Nonempty (Fin (n / 4)) := ⟨⟨0, by omega⟩⟩
  let V := EuclideanSpace ℝ β
  let term : ActualTerminalLogs F → V := fun a => E (terminalState F a)
  let grid : ComparisonGramRank.Grid (Fin (n / 4)) → V := fun x => E (G.state x)
  let diffs : ActualTerminalLogs F × ActualTerminalLogs F → V := fun p => term p.1 - term p.2
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range diffs)
  have term_diff (u v : ActualTerminalLogs F) : term u - term v ∈ W :=
    Submodule.subset_span ⟨(u, v), rfl⟩
  have grid_diff (x y : ComparisonGramRank.Grid (Fin (n / 4))) : grid x - grid y ∈ Wᗮ := by
    have hsub : W ≤ (ℝ ∙ (grid x - grid y))ᗮ := by
      apply Submodule.span_le.mpr
      rintro z ⟨⟨a, b⟩, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      obtain ⟨u, hu, hcu⟩ := a.2
      obtain ⟨v, hv, hcv⟩ := b.2
      simpa only [diffs, term, grid, terminalState_eq_word F a u hu hcu,
        terminalState_eq_word F b v hv hcv] using
        G.terminal_directions_orthogonal (by omega) E he x y u v hcu hcv
    exact (Submodule.mem_orthogonal' W (grid x - grid y)).mpr
      (fun z hz => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hz))
  let term' := fun a => W.orthogonalProjectionOnto (term a)
  let grid' := fun x => Wᗮ.orthogonalProjectionOnto (grid x)
  have dterm (u v : ActualTerminalLogs F) : dist (term' u) (term' v) = dist (term u) (term v) :=
    projection_dist_eq W (term u) (term v) (term_diff u v)
  have dgrid (x y : ComparisonGramRank.Grid (Fin (n / 4))) :
      dist (grid' x) (grid' y) = dist (grid x) (grid y) :=
    projection_dist_eq Wᗮ (grid x) (grid y) (grid_diff x y)
  have hgrid := comparison_grid_finrank grid' hs
    (fun x y u v h => by
      rw [dgrid, dgrid]
      exact G.distance_eq_of_comparison (by omega) E he h)
    (fun x => (Wᗮ.norm_orthogonalProjectionOnto_apply_le (grid x)).trans (hball (G.state x)))
    (fun x y h => by
      rw [dgrid]
      exact hgap (G.state x) (G.state y) (fun e => h (hG e)))
  have hcard : Nat.card (ActualTerminalLogs F) = n.factorial := card_actualTerminalLogs F (by omega)
  obtain ⟨hN, hfin⟩ := Nat.card_pos_iff.mp (by rw [hcard]; exact Nat.factorial_pos _)
  let _ : Nonempty (ActualTerminalLogs F) := hN
  let _ : Finite (ActualTerminalLogs F) := hfin
  let _ : Fintype (ActualTerminalLogs F) := Fintype.ofFinite _
  have hterminal := FiniteEuclideanPacking.ceil_log_card_le_of_family term' hs
    (fun a => (W.norm_orthogonalProjectionOnto_apply_le (term a)).trans (hball (terminalState F a)))
    (fun a b h => by
      rw [dterm]
      exact hgap (terminalState F a) (terminalState F b)
        (fun e => h (terminalState_injective F e)))
  rw [Nat.card_eq_fintype_card] at hcard
  rw [hcard] at hterminal
  have hadd := (Nat.add_le_add hterminal hgrid).trans_eq W.finrank_add_finrank_orthogonal
  simpa only [Fintype.card_fin, finrank_euclideanSpace, V] using hadd

end

end WitnessGeometry.DynamicalLowerBound

#print axioms WitnessGeometry.DynamicalLowerBound.actual_exponential_dimension
#print axioms WitnessGeometry.DynamicalLowerBound.actual_additive_dimension
