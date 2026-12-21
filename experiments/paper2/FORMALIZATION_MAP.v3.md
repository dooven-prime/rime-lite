# Paper II v3.0 Formalization Map

Lean companion: `lean/` (package `paper2_v3_companion`, Lean `v4.33.0`, Mathlib `db584cd6`).
Root module `Paper2.lean` imports `Paper2.Projectors`, `Paper2.DirectGraph`, `Paper2.CommutatorSupport`, `Paper2.Interface`.

## Module tree (standalone, no `Paper4` dependency)

```
RubikSpectralCert            (vendored Paper I v3.0 certificate package, 16 files)
  -> Paper2/Hermitian.lean   exact Hermiticity of QT and HT; rho(g)^H = rho(g^-1)
  -> Paper2/Joint.lean       [QT, HT] = 0 (from Paper I), P9 labels p9, p9dim, sectors E i, R2
  -> Paper2/Projectors.lean  nine exact QH projectors Q s, Proposition 5.1
  -> Paper2/DirectGraph.lean exact 10-edge direct graph, block locality, degrees, S1 invariance
  -> Paper2/CommutatorSupport.lean  per-axis averages, suppNc, suppNcReg, Type I/II
  -> Paper2/Interface.lean   stable downstream API
Paper2.lean                  root aggregator
Paper2AxiomAudit.lean        axiom audit (81 declarations)
```

This companion hosts the shared Hermitian and joint-spectral base in
`Paper2/Hermitian.lean` and `Paper2/Joint.lean`, under namespace `Paper2`.
No `Paper4` library or external project path is required.

## Downstream API: `Paper2/Interface.lean`

Downstream packages should `import Paper2.Interface` and work in namespace `Paper2`.

| Consumer need | Interface declarations |
|---|---|
| Joint-spectral base (Paper IV v3.0, transport-coarse-graining) | `QT`, `HT` (the Paper I definitions `RubikSpectralCert.QT`, `RubikSpectralCert.HT`; not re-aliased in `Paper2`, to avoid ambiguity in files opening both namespaces), `QT_isHermitian`, `HT_isHermitian`, `QT_comm_HT`, `p9`, `p9Q`, `p9H`, `p9dim`, `p9QInt`, `p9HInt`, `p9Q_eq`, `p9H_eq`, `E`, `jointSpace`, `Q`, `Q_sum`, `Q_mul_self`, `Q_mul_ne`, `Q_isHermitian`, `Q_ne_zero`, `Q_range_eq_E`, `QT_mul_Q`, `HT_mul_Q`, `QT_eq_sum_Q`, `HT_eq_sum_Q`, `Q_complete_orthogonal_family` |
| Direct transport and block helpers (Paper III v3.0, transport-coarse-graining) | `DirectEdge`, `directEdge_iff`, `directEdge_iff_anyBlockEdge`, `directEdge_symm`, `exact_10_edge_direct_graph`, `exact_10_edges`, `cpConj`, `epConj`, `coConj`, `eoConj`, `Q_mul_rho_mul_Q`, `blockProj`, `Qcp`, `Qep`, `Qco`, `Qeo`, `maskCp`, `maskEp`, `maskCo`, `maskEo`, `Q_blockDiag4`, `rho_blockDiag4` |
| Noncommutative support | `suppNc` (sector-restricted action support), `suppNcReg` (occupancy-based registered support), `exact_sectorRestricted_action_support_table`, `exact_suppNc_table`, `registered_vs_action_support` |

Migration note for packages built on the earlier tree (`paper3-v3`, `transport-coarse-graining`):
they vendor the former `Paper4/Hermitian.lean`, `Paper4/Joint.lean` and use `open ... Paper4`.
To move onto this release, vendor `Paper2/Hermitian.lean`, `Paper2/Joint.lean`,
`Paper2/Projectors.lean`, `Paper2/DirectGraph.lean`, `Paper2/CommutatorSupport.lean`,
`Paper2/Interface.lean` from this package and drop `Paper4` from the `open` clauses; the
declaration names are identical, only the namespace changed from `Paper4` to `Paper2`.
Those downstream packages were not modified in this revision.
All declarations live in namespace `Paper2`. Sectors are 0-indexed in Lean: `0 = S1, …, 8 = S9`.

## Conventions checked

- Generator indexing: `genAxis g = g / 6`, quarter turns are `g % 3 ≠ 2`. Per-axis quarter turns:
  axis 0: `0,1,3,4`; axis 1: `6,7,9,10`; axis 2: `12,13,15,16` (`axisQuarterMoves_spec`).
- 228-dimensional space `ι = (Fin 8 × Fin 8) ⊕ ((Fin 12 × Fin 12) ⊕ (Fin 8 ⊕ Fin 12))`:
  cp (64) ⊕ ep (144) ⊕ co (8) ⊕ eo (12).
- Sector labels `(6q, 3h)`: `p9QInt = [6,5,5,3,2,3,4,0,2]`, `p9HInt = [3,3,2,3,3,2,1,3,1]`, matching the Paper II sector table S1…S9.
- Block order in locality tuples: `(cp, ep, co, eo)`.

## Statement ↔ declaration

| Paper II v3.0 statement | Lean declaration(s) | File |
|---|---|---|
| Exact Hermiticity of QT and HT, exact commutativity | `QT_isHermitian`, `HT_isHermitian`, `QT_HT_commute`, `R1_hermitian_commuting` | Hermitian |
| Orthogonal joint decomposition matching P9 (nine sectors, dimensions, completeness) | `finrank_E`, `E_orthogonal`, `E_iSup_eq_top`, `jointSpace_eq_bot_of_not_p9`, `R2_orthogonal_joint_decomposition` | Joint |
| Spectral decompositions `QT = sum p9Q s • Q s`, `HT = sum p9H s • Q s` | `QT_eq_sum_Q`, `HT_eq_sum_Q` | Interface |
| Nine exact QH projectors, Hermitian, orthogonal idempotents, sum = 1 | `Q_mul_self`, `Q_mul_ne`, `Q_sum`, `Q_isHermitian`, `Q_ne_zero` | Projectors |
| Range of `Q s` is the joint eigenspace `E s` | `Q_range_eq_E` | Projectors |
| Proposition 5.1 (unconditional for the Rubik averages) | `prop_5_1_primitive_idempotents`, `Q_mem_BQH`, `BQH_mul_Q` | Projectors |
| Direct edge iff some block component is nonzero | `directEdge_iff_anyBlockEdge`, `cp/ep/co/eo_block_zero_iff` | DirectGraph |
| Per-block edge tables | `cpEdge_table`, `epEdge_table`, `coEdge_table`, `eoEdge_table` | DirectGraph |
| Exact 10-edge census among 36 unordered pairs | `exact_10_edge_direct_graph` | DirectGraph |
| Block locality of the 10 edges | `exact_edge_block_locality` | DirectGraph |
| Degree sequence `(0,2,2,2,2,5,3,1,3)`, unique degree-5 hub S6 | `exact_degree_sequence`, `degreeK_eq_card` | DirectGraph |
| Exact G-invariance of S1 | `S1_offdiag_zero`, `S1_exact_G_invariance` | DirectGraph |
| Per-axis quarter-turn averages and block decomposition | `QT_axis`, `QT_axis_eq` | CommutatorSupport |
| cp commutative for all axis pairs; ep, co, eo noncommutative for `a ≠ c` | `QT_axis_cp_comm`, `QT_axis_ep_noncomm`, `QT_axis_co_noncomm`, `QT_axis_eo_noncomm`, `QT_axis_noncomm` | CommutatorSupport |
| Physical block support table | `blockSupp`, `mem_blockSupp_iff`, `exact_blockSupp_table` | CommutatorSupport |
| Registered `Supp_nc` table of Paper II | `suppNcReg`, `mem_suppNcReg_iff`, `exact_suppNc_table` | CommutatorSupport |
| Sector-restricted action support `Π_b [QT^a, QT^c] Π_b Q_s ≠ 0` and its exact table | `suppNc`, `mem_suppNc_iff`, `exact_sectorRestricted_action_support_table` | CommutatorSupport |
| Registered vs action support differ exactly on S7, S9 | `registered_vs_action_support`, `action_support_overlap_count` | CommutatorSupport |
| 15 overlap pairs = 9 Type I edges + 6 false-positive nonedges | `exact_overlap_15_decomposition` | CommutatorSupport |
| Type I edges | `typeI_edges_certified` | CommutatorSupport |
| Six false positives | `false_positive_nonedges_certified` | CommutatorSupport |
| Unique Type II edge S8--S9 on cp | `unique_typeII_edge` | CommutatorSupport |

## Finding on `Supp_nc`

Paper II v2.0 (line 422) defines `Supp_nc(α) = {b : Π_b Q_α ≠ 0 ∧ max ‖Π_b [QT^a,QT^c] Π_b‖_F > τ}`.
Read literally, this gives `Supp_nc(S1) = {ep}`, because S1 occupies ep and the ep block is noncommutative,
while the printed table gives `∅`.

The sector-restricted action predicate `∃ a c, Π_b [QT^a,QT^c] Π_b Q_s ≠ 0` does give `∅` for S1,
but the Lean kernel shows it also gives `∅` for S7 and S9 (checked independently in floating point:
`‖[QT^a,QT^c] Q_s‖ ≈ 1e-15` on every block for s = S1, S7, S9, although only S1 is G-invariant).
Its table is:

| Sector | action support `suppNc` | registered `suppNcReg` |
|---|---|---|
| S1 | ∅ | ∅ |
| S2 | {eo} | {eo} |
| S3 | {ep, eo} | {ep, eo} |
| S4 | {ep, co} | {ep, co} |
| S5 | {eo} | {eo} |
| S6 | {ep, eo} | {ep, eo} |
| S7 | ∅ | {ep, co, eo} |
| S8 | ∅ | ∅ |
| S9 | ∅ | {co} |

Under the action support only 8 pairs have nonempty overlap, containing only 5 of the 10 edges.
The registered table is reproduced exactly by `suppNcReg`:
(the manuscript writes this registered support as `Supp_nc^reg` and reserves `Supp_nc` for the
sector-restricted action support; the exclusion `s ≠ S1` is a finite-instance convention for this
Rubik realization, not a general definition)

`s ≠ S1 ∧ Π_b Q_s ≠ 0 ∧ block b noncommutative`, where the exclusion of S1 is justified by its exact G-invariance.
The v3.0 manuscript uses this registered definition and presents the separate
action-support table and its failure to determine direct transport.

## Outside the Lean Inventory

- Frobenius-norm tables and threshold policy (numerical companions).
- `A_EP` Wedderburn decomposition and its componentwise commutator census:
  independently checked by exact rational arithmetic in
  [check_ep_algebra_v3.py](validation/check_ep_algebra_v3.py), not Lean.
  The historical `ep_algebra.py` prints only the `(0,1)` pair on each central
  component. A zero for that pair does not imply that all three axis averages
  commute there. The new control checks `(0,1)`, `(0,2)`, and `(1,2)` and
  verifies that every `M_2` component has a noncommuting pair.
- Transport–Non-Invariance Identity and block-locality theorem (general exact statements, unchanged).
