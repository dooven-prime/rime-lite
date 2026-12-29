# Paper V v3.0 statement-to-source map

Lean 4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
Entry point: `lean/Paper5.lean`.

## Modules

| Module | Manuscript |
| --- | --- |
| `lean/Paper5/SupportPartition.lean` | Theorem 3.1, Theorem 4.1, Lemma 6.1, Lemma 6.2 |
| `lean/Paper5/CenteredBracket.lean` | Proposition 5.1 |
| `lean/Paper5/DepthAndCarrierBounds.lean` | Propositions 8.3, 8.4, 8.5; Witnesses A, B, C |

## Main declarations

| Statement | Declarations |
| --- | --- |
| Theorem 3.1 | `classify_exhaustive`, `classify_unique`, `signature_injective`, `four_classes_distinct` |
| Lemma 6.1 | `comp_eq_zero_iff_range_le_ker`, `matrix_mul_eq_zero_iff_range_le_ker` |
| Lemma 6.2 | `comp_ne_zero_of_injective`, `comp_ne_zero_of_surjective` |
| Theorem 4.1 | `identical_direct_support`, `corner_comm_Y0`, `corner_comm_Y1`, `lieAlgebra_S0_eq`, `S0_channel_infinite_depth`, `S1_channel_present_depth_one`, `theorem_4_1` |
| Proposition 5.1 | `comm_entry_eq_single_term`, `proposition_5_1`, `proposition_5_1_distinct` |
| Proposition 8.3 | `sector_return_nesting`, `r_mono_of_le`, `r_mono_chain` |
| Proposition 8.4 | `routedSpace_le_carrierCorner`, `jointBlockMap_injective`, `finrank_carrierCorner_le`, `carrier_upper_bound`, `carrier_upper_bound_of_le_corner` |
| Proposition 8.5 | `nestedComm_mem_wordSpace`, `corner_wordSpace_le`, `lie_corner_le_cumulative`, `lie_corner_le_routed`, `lie_corner_finrank_le`, `skew_mem_span_range` |
| Witness B | `witnessB_r`, `witnessB_carrier`, `p_B`, `witnessB_lock` |
| Witness C | `witnessC_joint_zero`, `witnessC_joint_succ`, `witnessC_carrier_block`, `witnessC_decoupling_lag` |
| Witness A | `mRoutedSpace_A_eq_WA`, `witnessA_off_zero`, `witnessA_off_one`, `witnessA_off_succ_succ`, `witnessA_diag_zero`, `witnessA_diag_succ`, `mLieFiltration_XA_eq`, `witnessA_lie_corner_finrank`, `witnessA_three_layer_separation` |

## Audit

227 theorems and lemmas audited by `lean/Paper5AxiomAudit.lean`: 6 use no
axioms, 2 use `[propext]`, 19 use `[propext, Quot.sound]`, 200 use
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`,
`native_decide`, custom axioms, or project warnings.

## Not formalized

- Proposition 6.3, the constructible loci in the free block model.
- The numerical `S_4` case study and its direct-channel product audit.
- Theorems 9.1 and 9.3 and Proposition 9.2 use the exact characteristic-zero
  computation in `exact/characteristic_zero_replay.py`, not Lean proofs.
  The replay verifies rational nullspace upper bounds against every candidate
  row, modular minor lower bounds, the depth-two hyperplane, and closure at
  Lie depths 6 and 7. Its retained result is
  `results/characteristic_zero_certificate.v3.json`. The three-prime result
  remains a separate regression control. Both use the exact carrier data
  and spectral bases embedded in `exact/rubik_depth_separation_audit.py`.
- Indexing: Lean Lie filtrations put generators at bracket depth 0; the
  manuscript's `d_Lie` is 1-based. The nested form of Proposition 8.5 gives
  `Q_i L_{<= d} Q_j` inside `C_{d+1}(i,j)`, i.e. `L_d(i,j)` inside `C_d(i,j)`
  in the 1-based indexing.
