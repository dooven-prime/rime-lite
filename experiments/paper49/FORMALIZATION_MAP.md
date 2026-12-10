# Paper XLIX: Mathematical and Formalization Interfaces

[Manuscript](../../papers/paper49/Paper%20XLIX.md) |
[Reproduction](README.md) |
[Generic Lean library](lean/WitnessGeometry.lean)

The numbered manuscript uses Theorems 1--3 and Corollary 2.1. The
following table distinguishes actual-model results from generic tools
and from arguments supplied only in the text.

| Paper result | Source and declaration | Contract |
| --- | --- | --- |
| Theorem 1: actual comparison grid | [ActualComparisonGrid](lean/actual_grid/ActualComparisonGrid.lean), `exists_floor_comparison_grid`, `common_silent_grid_route` | Actual ranked seed, joint silent routing by tagged overlay, comparison-invariant distances and terminal-direction orthogonality |
| Theorem 1: high-order slice | [ProductVariance](lean/WitnessGeometry/ProductVariance.lean), `exists_four_slice_of_gap` | Unit-ball gap forces a nonzero fully centered literal slice; a slice is derived, not assumed |
| Theorem 1: Gram rank | [ComparisonFourier](lean/WitnessGeometry/ComparisonFourier.lean), [SpectralSupportRank](lean/WitnessGeometry/SpectralSupportRank.lean), [ComparisonGramRank](lean/WitnessGeometry/ComparisonGramRank.lean), `comparison_grid_finrank` | Four-site spectrum, multiaffine positivity and the exponential rank bound |
| Theorem 1: additive bound | [DynamicalLowerBound](lean/actual_grid/DynamicalLowerBound.lean), `actual_additive_dimension`; [FiniteEuclideanPacking](lean/WitnessGeometry/FiniteEuclideanPacking.lean) | Adds the packing dimension of the `n!` terminal logs to the orthogonal grid dimension |
| Theorem 2: rank-budget upper bound | [RankBudgetEmbedding](lean/WitnessGeometry/RankBudgetEmbedding.lean), [NearOrthogonalCode](lean/WitnessGeometry/NearOrthogonalCode.lean), [ActualRankBudget](lean/actual_grid/ActualRankBudget.lean), `exists_actual_rank_budget` | Near-orthogonal code existence and the actual log/placement signature; nonexpansion on code points for common words |
| Theorem 2: minimum and crossover | [DynamicalDimensionScale](lean/actual_grid/DynamicalDimensionScale.lean), `dynamicalDimension_attained`, `dynamicalDimension_logarithmic_scale`, `dynamicalDimension_at_critical` | Attained minimum, simplex upper bound, uniform logarithmic scale and `ceil(C_n/2) <= r_n(sqrt(2)) <= C_n-1` |
| Theorem 2: near-critical tool | [CriticalGramBound](lean/WitnessGeometry/CriticalGramBound.lean), [NearCriticalSphere](lean/WitnessGeometry/NearCriticalSphere.lean) | Trace-rank estimates, including radial normalization and the orthogonality endpoint |
| Corollary 2.1 | [DynamicalDimensionScale](lean/actual_grid/DynamicalDimensionScale.lean), `fixed_gap_static_bounds`, `fixed_gap_dynamical_bounds` | Static and dynamical orders on the same actual quotient, with constants depending on a fixed gap |
| Theorem 3: affine margin upper bound | [BranchingVariance](lean/WitnessGeometry/BranchingVariance.lean), `FairExperiment.margin_budget`; [ActualBranchingVariance](lean/actual_grid/ActualBranchingVariance.lean), `actual_affine_readout_bound` | Independent actual three-site experiments and `g/K <= 2/sqrt(floor(n/3))` for `n >= 3` |
| Section 4: explicit local realization | Manuscript; [local_restriction.py](controls/local_restriction.py) is a finite implementation | The all-parameter reconstruction, full-space action relations, sharp local gap and dimension bound remain paper proofs |
| Section 4: matching hybrid construction | Manuscript | `O(n^3 log n)` dimension and affine normalized margin `Omega(n^(-1/2))` remain paper proofs |
| Continuous unit-ball extensions | Manuscript, Kirszbraun plus projection | No Lean extension theorem is claimed; an existence-level extension need not be efficient or preserve all relations off-code |
| Section 6: error transport | Manuscript, using XLVIII's sharp depth | A sufficient perturbation budget, not an optimal noise-tolerance theorem |

## Dependency Architecture

The ten modules under `lean/WitnessGeometry/` import Mathlib and each
other, not the circular model. The five modules in `lean/actual_grid/`
consume the complete mirrored XLVIII input package. The circular
realizability and count retain their published XLV/XLVIII ownership;
the generic geometry alone does not imply a statement about actual
singleton-seed executions.

Both Lake locks use Lean 4.33.0 and the same nine fixed external revisions.
The replay compiles the generic library with `--wfail`, and all five
adapters with `-DwarningAsError=true`. It checks 51 generic and 24 adapter
declarations against the permitted transitive axiom set. One audited
intermediate theorem is private; its compiler-qualified name is retained
in the receipt. Audit counts do not denote the number of paper theorems.

The original proof inputs are listed in
[source-provenance.v1.json](source-provenance.v1.json); the numbered paper,
evidence scripts and documentation are bound separately by
[candidate-manifest.v1.json](candidate-manifest.v1.json).
