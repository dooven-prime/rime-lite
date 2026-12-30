# Paper XXVII v2.0 theorem-to-Lean map

The manuscript owns the mathematical statements and proofs. This map records
the Lean declarations that check the stated scopes, together with the concrete
finite context used by the Paper XXVII-to-XXVIII bridge.

| Manuscript scope | Lean modules | Formalized result and principal declarations |
|---|---|---|
| Section 2: mass, maturity, corridor surplus, and credit identities | `Paper27/Mass.lean`, `Paper27/Corridor.lean`, `Paper27/CreditBridge.lean` | `two_mul_collisionMass`, `corridor_surplus_eq`, `surplus_telescope`, `reset_surplus_telescope`, `credit_split_heavy_comb`, `credit_split_fallback`, `credit_split_n7`, `corridor_surplusLaw`, `corridor_creditLaw`, `corridor_comp_creditLaw`, `macro_budget_drop`. |
| Section 3: fixed `n=6` entry section and Theorem 3.5 | `Paper27/N6/EntryClassification.lean` and its symbolic and certificate modules | `lemma_3_1_short_entry`, `lemma_3_4_predecessor_comb`, `theorem_3_5_scope_partition`, `theorem_3_5_nonsync_96`, `theorem_3_5_sync_1704`, `theorem_3_5_typeII_only_4`, with sound positive and negative certificate checkers. |
| Theorem 4.3, lossy endpoint quotient for every `n ≥ 7` | `Paper27/Relation.lean`, `Paper27/LossyFamily.lean`, and `Paper27/Lossy/` | `lossy_endpoint_quotient_all_n`, `endpoint_quotient_witness`, `endpoint_quotient_no_factor_all_n`; balanced-tree certificates for `n = 7, 8, 9` and symbolic lifted-potential argument for `n ≥ 10`. These declarations check two tied witnesses and minimality. Corollary 4.4's complete fiber classification uses the manuscript argument and `shortest_exit_fiber_replay.py`. |
| Sections 5--8: fixed `n=7` carrier reconstruction, five-cell elimination, and 27-credit closure | `Paper27/N7/Carrier.lean`, `FiveCellData.lean`, `FiveCell.lean`, `LowTransport.lean`, `Closure.lean` | `ambient_selected_counts`, `lemma_5_1_carrier_reconstruction`, `lemma_5_2_packet_recursion`, `lemma_6_1_empty_shallow_cell`, `lemma_6_2_and_6_3_exhaustion`, `lemma_6_4_heavy_pair_exits`, `corollary_6_5_five_negative_spectra`, and `theorem_8_1_extremal_carrier_closure`. `theorem_7_3_low_transport` gives witnesses checked by `OffsetOneWitness.isValid`, not a proof of full `InMovedSlotRel` membership. |
| Section 9.3: portable transfer interface | `Paper27/TypedTransfer.lean`, `Paper27/RawToTypedBridge.lean` | `WellTypedContext`, `SameWitnessRealization`, `TypedTransferLift`, `SameWitnessProjectability`, `ProjectableUnitTransfer`, `RawToTypedBridge.projectable_origin`, and `rawToTypedBridge_implies_POS`. See the [bridge contract](BRIDGE_CONTRACT.v2.md). |
| Section 9.3: credit, alignment, and the finite bridge instance | `Paper27/CreditBridge.lean`, `Paper27/CanonicalAlignment.lean`, `Paper27/N7/ExtBridge.lean` | `failed_lift_retained`, `goodChannel_of_descentCertified`, `toCanonicalPath12_injective`, `symbolicAdapterAlignment_return_transport`, `ext_handoff_all_35`, `ext_returnChain_all_35`, `ext_telescoped_credit_all_35`, `ext_firstExit_ranks_all_35`, `ext_raw_origin_supply_all_35`, `ext_faithful_bridge_all_35`, `ext_finite_POS_all_35`, `ext_finite_POS_from_faithful_bridge_all_35`, `ext_alignment_return_transport_all_35`. |
| Axiom audit | `Paper27AxiomAudit.lean` | `#print axioms` reports for the listed theorem-facing declarations. |

The positive Low-Transport checker verifies word replay, parent roles, moved
slots, landing offsets, and length budgets. The plateau-distance check of
Section 7 establishes strict-exit minimality for the displayed witness
table separately. The auxiliary `IsEndpointShortest` predicate in
`Carrier.lean` minimizes over unrestricted words, which is stronger than
the manuscript's normalization among strict exits.

In Lemma 5.2, `D1` and `D2` denote the newer and older mass-two packets,
respectively. The v1 moved-slot JSON sorted those two packets by coordinate
for 14 witnesses. Use the ancestry order in (K) for source-addressed
comparisons.

## Concrete `n=7` bridge domain

`CarrierParam` is the product

\[
\{h_3,h_4,h_5\}\times S_3\times S_2.
\]

`allAmbient` enumerates its 36 cells. `allSelected` removes the single
predecessor exception `(h3, p123, id)`, leaving 35 contexts. The checked split
contains 30 selected contexts with `alpha ≠ p123` and 5 with `alpha = p123`.
The bridge theorems quantify over this exact `allSelected` list.

For each selected parameter `c`, the implementation builds the rank-five
source from the word `d p² d`. The upper rank-five-to-rank-four transfer uses
`p² d`. Its actual endpoint is connected to the canonical four-packet state
by a packetwise atom bijection. The canonical roles are the two atoms of `F4`,
the two atoms of `D1`, the two atoms of `D2`, and the singleton `s`. The
bijection is non-identity for every selected context.

The upper `ProofInterface` offers both `p d` and `p² d`. The first channel is
retained as a failed lift and the second reaches the canonical rank-four
section. The lower interface offers the selected reset word and reaches the
rank-one base. `ext_returnChain_all_35` composes these steps, and
`ext_telescoped_credit_all_35` checks the `30 → 27 → 0` budget chain.
`RawStrictExit` now records a source-addressed first exit: nonempty word,
final letter `d`, rank-preserving proper prefixes, rank drop 1, and actual
replay target. `RawToTypedBridge.lift_complete` requires the typed record to
realize that raw witness on the same source state and actual target, not
merely on the same defect and word. `TypedTransferLift` also requires
`WellTypedContext` on the source, actual target, and canonical target.
`wellTyped_canonical_of_handoff` records that a label-preserving handoff
transfers well-typedness from the actual target to the canonical target.
Raw replay does not identify the target distinguished packet with the image
of the source distinguished packet; `DistinguishedPacketTransported` names
the ancestry-continuous option without imposing it. `ext_faithful_bridge_all_35` instantiates
this contract on the 35 selected contexts, and
`ext_finite_POS_from_faithful_bridge_all_35` derives finite-scope POS from
raw origin supply plus that bridge. `ext_finite_POS_all_35` remains the
direct finite POS check. Separately, `symbolicAdapterAlignment_return_transport`
provides a general-`n` adapter alignment result, and
`ext_alignment_return_transport_all_35` instantiates its return transport on
the 35 selected contexts.

## Open boundary

The [bridge contract](BRIDGE_CONTRACT.v2.md) states the independent
coverage, lift, and recursive-admission obligations beyond this finite
instance.
