# QMSG-2 Kernel Proof Freeze v1

The two conclusions use the same four marked letters and the same literal
word counts. Exact character evaluation recovers the entire coefficient
vector on a specified horizontal fibre. Independently, a finite sum of
geometric and monotone coefficients counts its shortest words at each
element. Neither result assumes an oracle for shortest-word multiplicity.

| Result | Lean owner and declaration |
| --- | --- |
| Exact labelled centre inversion | [CentralCharacterInversion.lean](lean/QMSG/CentralCharacterInversion.lean), `centralCharacterMoment_inversion` |
| Exact character inversion for a specified horizontal fibre | [CentralCharacterInversion.lean](lean/QMSG/CentralCharacterInversion.lean), `markedAreaCharacter_inversion` |
| Primitive evaluations and the omitted-label witness on the rational coefficient space | [CyclotomicReconstruction.lean](lean/QMSG/CyclotomicReconstruction.lean), `primitive_evaluations_determine`, `omitted_divisor_witness`, `markedCounts_eq_of_primitive_evaluations` |
| All west-then-south suffixes, including the empty and pure south cases | [GeneralCornerCoefficients.lean](lean/QMSG/GeneralCornerCoefficients.lean), `card_closedSuffixWords_eq_generalCoefficient` |
| Actual integer geodesic strata | [GeodesicStratumCoefficients.lean](lean/QMSG/GeodesicStratumCoefficients.lean), `card_geodesicStratum_eq_coefficient` |
| Unique bounded stratum membership and whole-group multiplicity at `m >= 12` | [HeisenbergGeodesicMultiplicity.lean](lean/QMSG/HeisenbergGeodesicMultiplicity.lean), `geodesicWordsEquivStrata`, `markedShortestCount_eq_allGeodesicCoefficient` |

The nonzero modulus requirement belongs to the word metric. The lower
bound `m >= 12` is used for the four horizontal lifts in the whole-group
theorem. The suffix theorem is about integer closed paths at strict defect
`delta < min(i,j)` and does not depend on a modulus. In the double-reverse
branch shortestness gives this defect condition, and oriented literal
closure gives the suffix bijection. In the monotone branch the Lean
recurrence separates the three possible last letters; it is not a proof
of the Python slot implementation.

## Replay

The [manifest](qmsg2-proof-freeze.v1.json) identifies local source bytes,
the Lake lock and toolchain, and the transitive axiom sets of the selected
kernel declarations. It is an independent local proof identity, not a
release tag, archive deposit, or cold build receipt. It does not adopt
the arithmetic application or assert necessity of cyclotomic labels on
the restricted family of generated coefficient vectors.

Install the Lean toolchain named in `lean/lean-toolchain` through Elan
and make `lake` available. In a fresh copy of the manifest inputs, acquire
the pinned Mathlib dependencies and their cache using
`lake exe cache get` from `lean/`. From this directory run:

```text
python -B replay_qmsg2.py --verify-inputs-only
python -B replay_qmsg2.py
```

The replay builds `QMSG.QMSG2Audit`, checks the dependency checkouts against
the lock, and compares the reported Lean axiom sets with the manifest.
The [audit source](lean/QMSG/QMSG2Audit.lean)
also prints the exact central inversion, cyclotomic reconstruction,
suffix, and whole-group declaration types when executed with
`lake env lean QMSG/QMSG2Audit.lean` from `lean/`.
