# Paper XLV v2.0: Statement and Proof Map

This index maps Paper XLV, version 2.0, to its local proof libraries.
The separately distributed manuscript, bibliography and PDF are identified
by the file digests in `companion-manifest.v2.json`.
The machine-readable [claim map](claim-map.v2.json)
is checked against every declared axiom-audit target.

## Claim Map

| Manuscript claim | Current Lean interface | Source and boundary |
| --- | --- | --- |
| Theorem 4.1, actual realization of admissible log/compatible endpoint | `FusionLogSchedule.abstract_schedule_endpoint_iff`, `abstract_schedule_bounded_realization` | `lean/FusionLogSchedule/`; arbitrary legal named-packet start |
| Corollaries 4.2--4.3, budgeted normal form preserving full log and endpoint | `arbitrary_initial_log_endpoint_representative` | `lean/FusionLogInterpretation/`; budget `B(n,t,s)` and complete chronological log |
| Theorem 5.2 and Proposition 5.3, actual joint counts and endpoint fibres | `rawJointEquivSigma`, `card_rawJoint`, `card_rawActualLogFiber_of_reachable` | `lean/FusionLogEnumeration/`; exact literal endpoints and ordered records |
| Theorem 6.4, all-right exact minimum and surplus identity | `RealizesAllR.word_length_lower_bound`, `allRCanonicalWord_is_shortest`, `RealizesAllR.word_length_surplus_identity` | `lean/FusionLogAllR/`; specified complete log and literal endpoint |
| Corollary 6.5, unique shortest all-right word | `allR_existsUnique_minimum_word` | `lean/FusionLogAllR/`; raw chronological words |
| Theorem 7.1, exact endpoint-only distance and unique word | `En_eq`, `endpoint_existsUnique_minimum_word` | `lean/FusionLogEn/Endpoint.lean`; Lean uses a support potential, while the manuscript counts disjoint letter budgets |
| Corollary 7.2, exact cost and unique shortest word for the shifted target | `far_existsUnique_minimum_word` | `Far.lean`; the ratio uses `En_eq`, and global maximality is Theorem 8.1 |
| Theorem 8.1, rank-sensitive upper bound, exact radii, and global radius | `joint_representative_le_rank_bound`, `joint_rank_radius_exact`, `joint_radius_exact`, `joint_radius_unique_attainer` | `lean/FusionLogEn/JointRadiusCompression.lean`, `RankLayerExact.lean`, `FullRankDistance.lean`; singleton start |
| Theorem 8.1, matching intermediate-rank lower bound | `farLog_prefix_packed_letter_bounds`, `packedCarrierWord_exact_distance` | `lean/FusionLogEn/RankLayerExact.lean`; arbitrary raw realizing word |
| Theorem 8.1, unique maximizing joint object in every rank | `joint_rank_layer_unique_attainer` | `lean/FusionLogEn/RankLayerClassification.lean`; uniqueness is of the log/endpoint pair |
| Fusion-budget lemma and Finishing-budget lemma in Theorem 8.1 | `joint_representative_le_rank_bound`; internal stage and flow budget lemmas | `JointRadiusCompression.lean` and `FlowFinishSchedule.lean`; the manuscript separates the component budgets |
| Equality-rigidity lemma and packed endpoint | `layout_eq_farPrefix_of_tight`, `packedCarrierEndpoint_of_tight_finish`, `joint_rank_layer_unique_attainer` | `RankLayerUnique.lean`, `RankLayerClassification.lean`; the full-rank case uses its dedicated theorem |
| Equation (9.2), rank restriction in a deficit window | `rank_triangular_bound_of_joint_deficit` | `JointDistanceLayers.lean` |
| Equations (9.3)--(9.4), bounded defect prefix and shared slack budget | `near_extremal_canonical_encoding_witness`, `layoutChain_stage_saturated_of_slack_le` | `NearExtremalEncoding.lean` and `NearExtremalLocalization.lean` |
| Equations (9.5)--(9.6), exact carrier-chain deficit family | `carrier_chain_exact_distance` | `CarrierChain.lean`; the phase-pair lower counts are manuscript arithmetic |
| Equation (9.7), exact deficits 0, 1, 2 | `joint_radius_unique_attainer`, `joint_R_sub_one_layer_ncard`, `joint_R_sub_two_layer_ncard` | `JointRadiusCompression.lean` and `RankOneNearExtremal.lean` |
| Equations (9.8)--(9.9), deficit code and reconstruction | `canonical_word_eq_of_deficitCode_eq`, `FlowFinishSchedule.deficitCode_sum`, `FlowFinishSchedule.word_eq_of_deficitCode_eq` | `NearExtremalEncoding.lean` |
| Equation (9.10), rank-wise weak-composition count | `near_extremal_rank_ncard_bound` | `lean/FusionLogEn/NearExtremalCounting.lean` |
| Equation (9.11), weighted rank-wise bound | `near_extremal_rank_ncard_weighted_pow_bound` | Same local counting module; Lean statement is `ncard * 2^(s*(s-1)) ≤ 4^(k+1)` |
| Equation (9.13), geometric cumulative bound | `near_extremal_joint_ncard_geometric_bound` | `NearExtremalCounting.lean`; `3 * ncard + 4 ≤ 3 * (k+1) + 4^(k+2)` uses a finite sum and yields (9.12) |
| Corollary 10.1, registered observation compression | Follows from `joint_representative_le_rank_bound` and the complete-log projection | Manuscript corollary; it does not classify full-arc registrations |
| Corollary 10.2, minimum-log quotient radius `R(n)-2` | Paper XLVIII Theorem 3.2, `joint_rank_radius_exact`, `carrier_chain_exact_distance` | Cross-paper manuscript deduction; not a single exported Lean theorem |

## Source and Execution Boundary

The local workspace contains the necessary M4, M5 and registered-chain
libraries mirrored from `paper48-v1.0`, the All-R layer from
`paper45-v1.0`, and the new `FusionLogEn` research inputs. The
[source provenance](source-provenance.v2.json) records the original owner
commits and source hashes. Uncommitted research inputs have no invented
Git identity. Warning-cleaned mirrors retain the earlier instance
hypotheses through explicit compatibility binders; their v2 hashes and
adaptations are recorded separately from the owner bytes.

All project imports resolve inside `lean/`; only the nine locked
external Git packages are dependencies. The strict replay requires
`lake --no-cache --wfail build` and checks 484 distinct declarations in
the En, All-R and inherited-interface audits. The allowed transitive
axioms are `propext`, `Classical.choice` and `Quot.sound`. This is an
audit-target count, not the number of all transitive proof declarations.
Warnings-as-errors uses the source-declared linter configuration;
no new linter-disabling options were added for the mirror cleanup.

Both the weighted rank bound and finite geometric sum are formalized.
The carrier-chain distance is formalized; its phase-pair lower counts
are elementary paper consequences. Corollaries 10.1 and 10.2 remain
paper deductions, with no dedicated exported Lean theorem claimed.
In particular, the quotient-radius deduction uses Paper XLVIII v1.0,
Theorem 3.2; that neighboring paper's new results are not reowned here.

The arbitrary-start realization theorem and singleton-start exact radius
have different starting-domain hypotheses. Uniqueness of a maximizing
joint object does not assert unique shortest words for every
intermediate-rank target.

## Reproduction

Use the version-specific commands in the repository README or the separate
archive's root README. Fresh
receipts are written outside the owned inventory, under
`output/paper45-v2/` locally or `RUNNER_TEMP` in CI. A replay cannot
replace retained evidence. Matching external dependency caches may be
reused; this is not a network-cold rebuild of Mathlib.

The separate source archive uses this same v2 statement map. Its root README
is the standalone reproduction entry point; it does not require the PDF or
the repository-only candidate gate. The companion manifest records the
separately archived reader's digest.

The local files are an unpublished review candidate. Its v2 manifest,
local receipts and reader binding do not themselves constitute a Git
release, public companion archive or successful remote CI run.
