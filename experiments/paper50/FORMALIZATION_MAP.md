# Paper L Formalization Map

This map accompanies Paper L, *Composable Witness Geometry*. The manuscript
is maintained separately under `papers/paper50/` in the
[repository](https://github.com/dooven-prime/rime-lite). Its Lean sources
are in the local [Composable Witness Geometry proof package][lean].
The original declarations are retained. Three Paper L modules add the
zero-slack rank improvement, strengthened retention rates and critical-gap
equality listed below. The complete replay and axiom-audit entry is recorded
in the companion README. No release tag, DOI or frozen companion is assigned.

## Main Results

| Manuscript | Lean declaration and source | Evidence boundary |
|---|---|---|
| Section 1: carrier cardinality and bit budget | [ActualRelaxedExistence][existence]: `actualSummaryCard_formula`, `actualSummaryCard_le_bitBudget`; [ActualSlackConsequences][consequences]: `log_carrier_theta` | Finite values and logarithmic growth of the actual minimal quotient. |
| Theorem 2.1: terminal left-factor obstruction | [ActualFactorialContexts][contexts]: `exists_terminal_context_separation`, `actual_factorial_terminal_image_bound`; [LeftGeneratorFactor][left]: `actual_factorial_left_generator_terminal_image_bound` | Two fixed terminal outputs, actual contexts and terminal-image cardinality. No metric hypothesis on the factor. |
| Corollary 2.2: independent one-hot factors | [OneHotFactorDimension][onehot]: `weightedOneHot_factorial_dimension_bound`, `identity_oneHotCode_contract`; [ActualSlackConsequences][consequences]: `actual_oneHot_log_dimension_lower` | Factorial lower and identity upper bounds; their logarithmic scales match. This is not a general Euclidean dimension lower bound. |
| Theorem 3.1, (2)–(3): attainment, packing and construction | [ActualRelaxedDimension][dim]: `actualRelaxedJointDimension_attained`, `actualRelaxedJointDimension_le_constructed`; [ActualRelaxedExistence][existence]: `exists_actual_exact_joint_code`; [ActualRelaxedRankBound][rank]: `actualRelaxedJointDimension_packing_lower_bound` | One closed-ball minimum. Attainment includes zero slack and the critical gap; the near-orthogonal construction requires positive slack and a subcritical gap. |
| Theorem 3.1, (4): robust lower bound | [ActualRelaxedRankBound][rank]: `actual_relaxed_right_embedding_rank_lower_bound`, `actualRelaxedJointDimension_rank_lower_bound` | Adjustable `r` and inclusive slack budget; the lower bound needs only uniform control of complete right summaries. |
| Theorem 3.1, (4a): zero-slack improvement | [ZeroSlackComparisonRank][zero]: `card_width_lower_bound_of_gap_and_exact_comparison`; [ActualRefinements][refinements]: `actual_exact_right_embedding_rank_lower_bound`, `actualRelaxedJointDimension_exact_rank_lower_bound` | Positive slice energy suffices at zero error. The finite bound is `2^(ceil(beta*r)+1)-1` and still needs only complete-right nonexpansion. |
| Theorem 4.1: uniform scale and fixed slack | [ActualSlackContracts][contracts]: `dimension_order`; [ActualSlackScale][scale]: `uniform_log_dimension_bounds`; [ActualSlackThresholds][thresholds]: `matching_window`; [ActualSlackConsequences][consequences]: `fixed_slack_dimension_theta` | Common constants for the right, separate, and joint minima. Generator-only control at positive slack is not one of these contracts. |
| Corollary 4.2: polynomial and subexponential thresholds | [ActualSlackConsequences][consequences]: `polynomial_dimension_iff`, `subexponential_dimension_iff` | Eventual bounds on the actual dimensions; the right sides use Mathlib's `IsBigO` and `IsLittleO` along the size family. |
| Theorem 5.1: compactness plateau | [RelaxationPlateau][plateau]: `isCompact_feasibleSlacks`, `relaxedJointDimension_plateau`; [ActualSingularRelaxation][limits]: `actualRelaxedJointDimension_plateau` | Generic and actual zero-slack plateau. Exact feasibility is required; no rate for the plateau width is claimed. |
| Theorem 5.2: both orders of limits and varying slack | [ActualSingularRelaxation][limits]: `actual_retention_iterated_limits`; [ActualRefinements][refinements]: `exact_dimension_strengthened_exponential_lower_bound`, `strengthened_retention_majorant`, `strengthened_retention_at_exponential_slack`; [ActualSlackConsequences][consequences]: `log_exponential_schedule_theta` | The strengthened rate is `3*s^2*log(2)/32`, including the enlarged exponential-slack range. The rate comparison is on actual sizes `n+8`; a finite shift does not change the exponential coefficient. |
| Corollary 5.3: first dimension-drop upper bound | [ActualSlackRetention][retention]: `first_drop_upper_bound`; [ActualRefinements][refinements]: `strengthened_first_drop_upper_bound` | The original nonemptiness, positivity and exact-dimension bound are retained. The stronger exact exponential lower bound improves the final decay rate. No matching lower rate is asserted. |
| Corollary 5.4: critical retention and equality | [ActualSlackRetention][retention]: `critical_retention`; [CriticalOrthoplex][orthoplex-code]: `exists_critical_joint_code`, `relaxedJointDimension_critical_eq`; [ActualRefinements][refinements]: `actualRelaxedJointDimension_critical_eq`; [XLIX orthogonality bound][orthoplex] | Retention lies in `[1/2,1]` for all nonnegative slack. Equality (8) holds at `epsilon >= sqrt(2)-1`; its generic binary-operation version assumes at least two states. The threshold is sufficient, not claimed optimal. |

## Proof Interfaces

The terminal-factor chain is:
[fixed witness schedule][schedule] → [selected filtered product][product] →
[fixed-output comparison contexts][contexts] → [deterministic
generator factors][left]. The longer interval-maximum description is a
convenient paper proof of the selected context; the actual Lean proof
uses a selected sentinel and a three-record rank budget.

The geometric chain is:
[actual right-summary variation][variation] →
[quantitative centered slice][slice] →
[exact compression trace][trace] and [midpoint spectrum][spectrum] →
[generic approximate rank][quantitative] → [actual minimum][rank].
The trace computation is unnormalized: for slice size `M` and centered
energy per point `v`, the compression trace is `M^2 v`.

## Upstream And Replay

- [XLV v1.0][xlv] (`4d9aaa3`): Section 2 permits a finite atom set
  independent of the sites; Proposition 3.3 routes arbitrary placements
  of the same cyclic list of named packets. Two tagged copies on the
  original sites meet this contract. [XLV v2.0][xlv2] (`8786177`) retains
  the same mathematical routing interface in Section 2 and Proposition 3.3.
  The vendored XLVIII tree uses
  recorded lint-only backports from this v2 commit; no v2 radius or
  near-extremal theorem is imported. The overlay uses the frozen XLIX adapter.
- [XLVIII v1.0][xlviii] (`47894d3`): actual summary product, boundary
  schedules and exact minimal quotient.
- [XLIX v1.0][xlix] (`d95f414`): actual comparison grid, four-site
  Fourier identities and finite-potential label code.

The [proof package README][lean] records the pinned-toolchain replay.
The default Lake build checks both the generic and actual-model targets.
The independent rank-four control covers only `n=4,5,6` and does not
replace the proof of Theorem 2.1. No result of this draft certifies a
whole-ball associative or unital product.

[lean]: README.md#lean
[existence]: lean/ActualGrid/ActualRelaxedExistence.lean
[contexts]: lean/ActualGrid/ActualFactorialContexts.lean
[left]: lean/ActualGrid/LeftGeneratorFactor.lean
[onehot]: lean/ActualGrid/OneHotFactorDimension.lean
[dim]: lean/ActualGrid/ActualRelaxedDimension.lean
[rank]: lean/ActualGrid/ActualRelaxedRankBound.lean
[contracts]: lean/ActualGrid/ActualSlackContracts.lean
[estimates]: lean/ActualGrid/ActualSlackEstimates.lean
[scale]: lean/ActualGrid/ActualSlackScale.lean
[thresholds]: lean/ActualGrid/ActualSlackThresholds.lean
[retention]: lean/ActualGrid/ActualSlackRetention.lean
[consequences]: lean/ActualGrid/ActualSlackConsequences.lean
[plateau]: lean/ComposableWitnessGeometry/RelaxationPlateau.lean
[limits]: lean/ActualGrid/ActualSingularRelaxation.lean
[schedule]: lean/ActualGrid/FixedWitnessSchedule.lean
[product]: lean/ActualGrid/ActualRankFourProduct.lean
[variation]: lean/ActualGrid/ActualRelaxedComparisonGrid.lean
[slice]: lean/ComposableWitnessGeometry/QuantitativeCenteredSlice.lean
[trace]: lean/ComposableWitnessGeometry/ComparisonCompressionTrace.lean
[spectrum]: lean/ComposableWitnessGeometry/RobustComparisonGrid.lean
[quantitative]: lean/ComposableWitnessGeometry/QuantitativeComparisonRank.lean
[zero]: lean/ComposableWitnessGeometry/ZeroSlackComparisonRank.lean
[orthoplex-code]: lean/ComposableWitnessGeometry/CriticalOrthoplex.lean
[refinements]: lean/ActualGrid/ActualRefinements.lean
[xlv]: https://github.com/dooven-prime/rime-lite/tree/paper45-v1.0/papers/paper45
[xlv2]: https://github.com/dooven-prime/rime-lite/tree/87861777a9fab135b2b9a8a8e2f5cceed2aa899d/papers/paper45
[xlviii]: https://github.com/dooven-prime/rime-lite/tree/paper48-v1.0/experiments/paper48/lean
[xlix]: https://github.com/dooven-prime/rime-lite/tree/paper49-v1.0/experiments/paper49/lean
[orthoplex]: https://github.com/dooven-prime/rime-lite/blob/paper49-v1.0/experiments/paper49/lean/WitnessGeometry/NearCriticalSphere.lean#L246
