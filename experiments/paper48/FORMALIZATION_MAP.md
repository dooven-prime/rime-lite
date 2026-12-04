# Paper XLVIII: Formalization Map

The canonical mathematical source is
[Paper XLVIII](../../papers/paper48/Paper%20XLVIII.md). All local declarations
below retain namespace `HistoryContextAlgebra`; imported declarations retain
their original namespaces and proof ownership. Source revision and path
identities are in [source-provenance.v1.json](source-provenance.v1.json).

## Semantics

The paper assumes `n >= 3` and a labelled singleton seed. The upstream
executor's parameter `F` is a selection policy; these results observe
`fullLog`, not just `F`-selected events. A record stores the ordered parents
and their union, the last field being recoverable from the parents. The
two-packet Boolean trace records orientation, and is connected to actual
raw execution by the restriction theorem rather than substituted for it.

## Correspondence

| Paper statement | Source and principal declarations |
| --- | --- |
| Proposition 2.1, filtered product | [FilteredPacketInterpretation.lean](lean/FilteredPacketInterpretation.lean): `contextual_eventTrace_eq_filterMap`; [ActualSummary.lean](lean/ActualSummary.lean): `summarize_placed`, `summarize_fullLog`, `summarize_append` |
| Theorem 3.1, prefix elimination at every budget | [ActualSummary.lean](lean/ActualSummary.lean): `prefix_history`, `rightSeparates_of_twoSidedSeparates`, `budget_prefix_elimination` |
| Theorem 3.2, classification and explicit probes | [IsolationProbe.lean](lean/IsolationProbe.lean): `isolateWordMap`; [LogMinimality.lean](lean/LogMinimality.lean): `isolate_reads_packet`, `log_separating_probe`, `all_rank_log_minimality` |
| Theorem 3.2, attained minimal quotient and direct product | [MinimalSummary.lean](lean/MinimalSummary.lean): `isConstant_iff_rank_one`, `contextQuotientEquivActualMinimal`, `encoding_eq_implies_minimize_eq`, `MinimalSummary.mul`, `minimize_summarize_append` |
| Lemma 4.1, directed lower bound and attaining word | [TwoPacketGeometry.lean](lean/TwoPacketGeometry.lean): `directedCost_le_step`, `directedCost_le_length_to_ports`, `directedStem_at_ports`, `directedWord_length`; [TwoPacketTrace.lean](lean/TwoPacketTrace.lean): `firstFusionCost_exact` |
| Lemma 4.2, same ordered event forces the competing placement | [TwoPacketSeparation.lean](lean/TwoPacketSeparation.lean): `directedWord_rigid` |
| Corollary 4.3, exact pairwise depth including ties | [TwoPacketSeparation.lean](lean/TwoPacketSeparation.lean): `two_packet_exact_separation` |
| Theorem 4.4, actual-event restriction and uniform bound | [PairRestriction.lean](lean/PairRestriction.lean): `pairLog_eq_filtered_actual`, `sharp_log_separating_suffix` |
| Theorem 4.4, maximum over physical sites | [TwoPacketMaximum.lean](lean/TwoPacketMaximum.lean): `firstFusionCost_le_sharpDepth`, `exists_sharp_two_packet` |
| Theorem 4.4, reachable equal-log lower-bound pair | [TwoPacketRealization.lean](lean/TwoPacketRealization.lean): `reachable_twoPlacedMap`, `short_actual_suffix_nil`; [SharpDistinguishingDepth.lean](lean/SharpDistinguishingDepth.lean): `sharp_depth_witness`, `sharp_right_depth`, `sharp_twoSided_depth` |
| Section 5, actual rank-slice cardinality bridge | [XLVRankBridge.lean](lean/XLVRankBridge.lean): `actualRawSliceEquivXLV`, `card_actualRawSlice` |
| Section 5, exact number of quotient classes | [QuotientCounting.lean](lean/QuotientCounting.lean): `terminalLogsEquivXLV`, `actualMinimalEquivRankSlices`, `card_logContextQuotient` |

Proposition 2.1 names the existing product result; the numbering adds no new
formal theorem. All 17 local Lean files are unchanged from the selected
research sources. There are no added peripheral formalization goals.

## Dependencies and Proof Boundaries

The cardinality proof reuses XLV M5 `card_rawJoint` and
`card_rawActualLogFiber_of_reachable` after constructing equivalences with
the actual XLVIII types. The exact-depth proof does not import M5
enumeration as a premise. The 72 upstream modules are an import closure of
the fixed public M5 source commit, not a new release of XLV.

In Theorem 4.4, equal old logs determine equal source-atom partitions.
The paper therefore chooses representatives from different packets on both
sides directly. The existing Lean restriction argument also covers the
more general one-side-coalesced case; simplifying the paper proof does not
change the formal statement or require a source edit.

Section 5's growth estimate is a paper deduction. Its quadratic realization
comparison cites [Paper XLV v1.0](https://doi.org/10.5281/zenodo.24187197),
Corollary 4.2 and Theorem 6.4, and uses the final-phase rotation argument.
The paper writes the two maxima separately as `R_n^joint` and
`R_n^quotient`, with `R_n^quotient <= R_n^joint <= R_n^quotient + n - 1`.
Section 6's KR projections and strictness comparisons are proofs in the
paper, with the actual-identity root convention stated explicitly. These
claims are not included in the local 30-declaration Lean audit.

[AxiomAudit](lean/AxiomAudit.lean), [CountingAudit](lean/CountingAudit.lean)
and [SharpDepthAudit](lean/SharpDepthAudit.lean) select 11, 6 and 13
declarations. [replay_lean.py](validation/replay_lean.py) builds the isolated
project and checks exactly these declaration names and axiom sets. The
result is retained in [lean-replay.v1.json](results/lean-replay.v1.json).
