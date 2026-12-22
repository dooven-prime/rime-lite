# Paper III v3.0: Formalization Map

Lean companion: `lean/` (package `paper3_v3_companion`, Lean `v4.33.0`, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`).
Root module `Paper3.lean` imports `Paper3.LinearMapKernel`, `Paper3.Abstract`,
`Paper3.RubikObstructions`, and `Paper3.DisjointPairCensus`. All Paper III
declarations are in namespace `Paper3`.
Sectors are 0-indexed in Lean: `0 = S1, …, 8 = S9`. Physical blocks: `Block.cp, .ep, .co, .eo`.

The package contains 23 unchanged upstream modules from the published
`paper1-v3.0` and `paper2-v3.0` content commits. Paper III consumes
`Paper2.Interface`; no Paper IV source is required. File identities and
adaptations are recorded in `source-manifest.v3.json`.

`Paper3AxiomAudit.lean` requests 63 declaration audits. The strict replay
checks their axiom sets against `[propext, Classical.choice, Quot.sound]`
and writes a separate runtime receipt. See the package README for commands.
Historical build logs, including their shared-dependency warnings, are not
fresh acceptance evidence for this preparation.

## Statement ↔ declaration

| Paper III v3.0 statement | Lean declaration(s) | File |
|---|---|---|
| Image--kernel criterion over a semiring | `linearMap_comp_eq_zero_iff_range_le_ker`, `linearMap_comp_ne_zero_iff_exists_range` | LinearMapKernel |
| Linear-map promotion from injectivity or equal ranges | `linearMap_comp_ne_zero_of_injective_on_range`, `linearMap_comp_ne_zero_of_range_eq` | LinearMapKernel |
| Complete orthogonal sectorization (§2.1) | `OrthogonalProjectorFamily` | Abstract |
| Theorem 2.2 (Transport–Non-Invariance Identity), `Σ_{i≠j}‖Q_i U Q_j‖_F² = ‖(I−Q_j) U Q_j‖_F² = ½‖[U,Q_j]‖_F²` | `OrthogonalProjectorFamily.transport_noninvariance`, `OrthogonalProjectorFamily.frobSq_outgoing`, `OrthogonalProjectorFamily.frobSq_commutator_eq_two_mul_outgoing` | Abstract |
| Corollary 2.3 (no outgoing off-diagonal edge iff `[U,Q_j]=0`, for unitary `U`) | `OrthogonalProjectorFamily.no_outgoing_edge_iff_commute` (uses `incoming_eq_outgoing`) | Abstract |
| Theorem 3.3 (Composition-to-Path Inclusion), factor form | `composition_ne_zero_imp_factors` | Abstract |
| Theorem 3.3, triple form and graph form `G²_comp ⊆ G_S²` | `twoStepComposition_imp_twoStepSupport`, `compositionGraph_subset_supportGraphSq` | Abstract |
| Definition 3.5 (path-level obstruction) | `PathObstruction` | Abstract |
| Theorem 4.1 (Image–Kernel Criterion) `AB = 0 ↔ im B ⊆ ker A` | `image_kernel_criterion`, `mul_eq_zero_iff_forall_mulVec`, `mul_ne_zero_iff_not_range_le_ker` | Abstract |
| Proposition 4.5 (Exact local promotion criterion) and sufficient certificates (1), (2) | `promotion_criterion`, `promotion_of_injective_on_range`, `promotion_of_range_eq` | Abstract |
| Physical-block decomposition and block preservation (§4) | `BlockDecomposition`, `BlockPreserving`, `DisjointBlockSupport` | Abstract |
| Theorem 4.2 (Disjoint Endpoint Block-Support Obstruction), length one and two | `direct_block_obstruction`, `two_step_block_obstruction` | Abstract |
| Theorem 4.2 / Corollary 4.4 (all lengths `L ≥ 1`), routed composition along a `List` of steps | `routedComposition`, `routedComposition_nil`, `routedComposition_cons`, `all_length_block_obstruction` | Abstract |
| Corollary 4.3 (hybrid sectors do not switch blocks): block-preserving maps have no cross-block component | `no_block_switching` | Abstract |
| Exact four-block decomposition of the 228-dimensional space | `PiB`, `PiB_blockDecomposition` | RubikObstructions |
| `Q_1,…,Q_9` and the 18 face-turn matrices preserve the physical blocks | `Q_blockPreserving`, `rho_blockPreserving`, `blockDiag4_blockPreserving` | RubikObstructions |
| `Paper2.Q` is an exact complete orthogonal projector family | `rubikProjectors` | RubikObstructions |
| Exact physical-block support table (S1: cp+ep; S2: eo; S3: ep+eo; S4: ep+co; S5: eo; S6: ep+eo; S7: all; S8: cp; S9: cp+co) | `exact_blockSupp_table`, `blockSupp`, `mem_blockSupp_iff`, `blockSupported_iff`, `Qcp/Qep/Qco/Qeo_eq_zero_iff` | RubikObstructions |
| Canonical ten-edge direct support graph, exact (no threshold) | `exact_10_edge_support_graph`, `SupportEdge`, `supportEdge_iff_directEdge`, `supportEdge_symm`, `adjB_iff` | RubikObstructions |
| Disjoint block support, decidable form | `disjointB`, `disjointB_iff`, `disjointBlockSupport_symm` | RubikObstructions |
| Thirteen unordered pairs have disjoint block support | `disjoint_pairs_census` | RubikObstructions |
| Canonical five two-step graph-only pairs, exhaustive | `graphOnlyPairB_eq_canonicalFive`, `graph_only_pairs_classification` | RubikObstructions |
| S6–S9 has intermediates S4 and S7 | `S6_S9_intermediates` | RubikObstructions |
| Prop. 5.1 (1): disjoint supports; direct endpoint edge absent | `canonicalFive_disjoint`, `canonicalFive_graph_data`, `direct_vanishing_of_disjoint` | RubikObstructions |
| Prop. 5.1 (2): both adjacent edges strictly nonzero | `canonicalFive_adjacent_edges_nonzero`, `canonicalFive_graph_data` | RubikObstructions |
| Prop. 5.1 (3): exact two-step vanishing over all `18²` pairs (listed intermediate) | `canonicalFive_two_step_vanishing` | RubikObstructions |
| Prop. 5.1 (3): exact two-step vanishing for every intermediate sector | `canonicalFive_two_step_vanishing_any_intermediate` | RubikObstructions |
| Prop. 5.1 (4): exact all-length vanishing | `canonicalFive_all_length_vanishing`, `all_length_vanishing_indexed`, `all_length_vanishing_of_disjoint`, `stepsOf` | RubikObstructions |
| Path-level obstruction (Def. 3.5), both orientations, every intermediate | `canonicalFive_pathObstruction`, `canonicalFive_pathObstruction_any_intermediate` | RubikObstructions |
| Complete disjoint-support distance census: distances two, three, four, and disconnected | `censusDistanceTwoPairs_exact`, `censusDistanceThreePairs_exact`, `censusDistanceFourPairs_exact`, `censusDisconnectedPairs_exact` | DisjointPairCensus |
| Cardinalities 5, 4, 2, 2; eleven reachable pairs, thirteen disjoint pairs | `censusDistanceTwoPairs_card`, `censusDistanceThreePairs_card`, `censusDistanceFourPairs_card`, `censusDisconnectedPairs_card`, `censusReachableDisjointPairs_card`, `censusDisjointPairs_card` | DisjointPairCensus |
| The four distance classes exhaust disjoint-support endpoint pairs | `censusDisjointPairs_exact`, `censusDistanceClasses_exhaust_disjointPairs` | DisjointPairCensus |

## Notes

- **S1 support.** The exact Paper II table gives S1: `cp, ep`, of dimension 20. S1 is isolated in the direct support graph.
- **Exhaustiveness.** The five canonical pairs exhaust the distance-two disjoint-support cases, not all possible image--kernel obstructions. The complete census separates thirteen disjoint-support pairs into classes of sizes 5, 4, 2, and 2. Its finite graph search and the arbitrary-length operator-vanishing theorems have different roles; the package does not provide a generic graph-distance API.
- **Disconnected pairs.** S1–S2 and S1–S5 are the disconnected disjoint-support pairs. S5 and S7 share EO support and are outside this census.
- **Second intermediate.** S6–S9 has paths through S4 and S7. The vanishing theorems quantify over every intermediate.
- **Boundary.** A general graph-to-composition promotion theorem is not included. Nothing depends on the full-`G` commutant or on `dim End_G(V) = 610`.
- **Corollary 2.3** is stated for unitary `U`, as in Theorem 2.2. Without unitarity, the absence of outgoing edges does not force commutation.
