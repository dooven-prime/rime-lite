# Manuscript-to-Lean correspondence

The manuscript entry is
[MANUSCRIPT.md](../../../../papers/unnumbered/symmetry_reduced_moment_reconstruction/MANUSCRIPT.md).
Its bytes and bibliography are checked against the original archive
manifest, without keeping a duplicate `paper/` directory. This map's
navigation is repository metadata; the original standalone map is in Zenodo.
The two audit files specify the 78 selected declarations; their names,
source bytes, dependency lock, and reported axiom sets are manifest-bound.
These correspondences identify proof content, not independent validation
of the manuscript's interpretation or novelty.

| Manuscript result | Included owner and representative declarations |
| --- | --- |
| Theorem 2.1, orbit sums and first hit | `OrbitCountResolution.lean`: `twistedCountTrace_eq_centralizer_mul_orbitSum`, `twistedCountTrace_eq_iff_orbitSum_eq`; `AdjointOrbitDetection.lean`: `first_twistedCountTrace_pos` |
| Proposition 2.2, same-endpoint products | `DiagonalPowerTrace.lean`: `powerTwistedTrace_eq_orbitMoment`; `CountPrefixReconstruction.lean`: `mixedLengthTrace_eq_orbitMixed` |
| Theorem 3.1 and adjacent-kernel specialization | `AdjointCostLipschitz.lean`: `conjugate_cost_gap_le_shortest_projected`, `ConjugationPath.cost_gap`; `CongruenceDepthAction.lean`: `depth_conjugate_cost_gap`; `SL2AdjacentKernel.lean`: `primePowerAdjacentKernelEquiv`; `SL2AdjointAction.lean`: `adjacentChart_conjugate` |
| Theorem 4.1, moment reconstruction | `OrbitMomentReconstruction.lean`: `histogram_eq_of_first_moments`, `histogram_eq_of_sparse_moments`; `SymmetryReducedMoments.lean`: `histogram_eq_of_symmetry_reduced_moments` |
| Theorem 5.1, joint geodesic histogram | `JointGeodesicHistogram.lean`: `orbitJointCount_eq_of_mixed_traces`, `orbitDistanceCount_eq_zero_difference` |
| Theorem 5.2, finite prefixes | `CountPrefixReconstruction.lean`: `countPrefix_histogram_eq_of_mixed_traces`; the all-budgets extension is in the paper |
| Theorem 6.1, mod-three degrees five and four | `SL2MomentSymmetries.lean`: `modThree_histogram_eq_of_five_mixed_traces`; `SL2FixedWeightMoments.lean`: `modThree_prefix_eq_of_five_mixed_traces`, `modThree_split_has_weights228`, `modThree_nonsplit_support_le_two`, `modThree_prefix_eq_of_four_mixed_traces`, `modThree_orbitJointCount_eq_of_four_mixed_traces` |
| Proposition A.1, real fixed-weight sharpness | `FixedWeightMomentReconstruction.lean`: `fixed228_reconstruction`, `histogram_eq_of_four_moments_weights228`, `fixed228_three_moments_not_enough_real` |
| A counting tool for Section 7 examples | `KernelMidpointMultiplicity.lean`: `kernel_geodesicCount_midpoint`; the numerical examples themselves are outside this package |

All owner filenames above are relative to `lean/QMSG/`. Imported helper
modules may contain additional declarations; inclusion in the source closure
does not add them to the selected audit inventory.

## Paper-only results

- Proposition A.2: rational three-moment uniqueness, including its elliptic
  curve descent and rational-point exclusion, plus its integer sharpness.
- Corollary 6.2: degree-three sufficiency using Proposition A.2.
- Corollary 5.3: the finite Cayley--Hamilton length cutoff.
- Theorem 7.1: the paper's global alphabet-conjugation non-identifiability
  argument. The companion does not present it as an audited declaration.
- Sections 6--7 numerical tables and examples: finite Python controls, not
  premises of the all-parameter Lean statements.

In particular, the formal four-moment theorem over the reals does not stand
in for the rational three-moment theorem. An assumption that the relevant
elliptic curve has no rational point in `-1 < X < 0` would leave the latter
theorem conditional, not complete its formalization.
