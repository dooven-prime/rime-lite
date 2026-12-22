# Paper IV v3.0 — Formalization Map

Lean companion: [lean/](lean/) (toolchain `leanprover/lean4:v4.33.0`, Mathlib rev `db584cd6d46c92f209a44c0f1c829460d327499d`).
Fixed upstream sources: 16 Paper I files from `paper1-v3.0` and seven Paper II files from `paper2-v3.0`, recorded in [source-manifest.v3.json](source-manifest.v3.json). Paper IV imports `Paper2.Interface`; the former local `Paper4.Hermitian` and `Paper4.Joint` copies are omitted.
From `experiments/paper4/lean/`, build with `lake build` and run the separate audit with `lake env lean Paper4AxiomAudit.lean`.
The audit file requests 34 declarations. The supplied historical audit lists only `[propext, Classical.choice, Quot.sound]`, but its build logs report a locally modified Mathlib checkout. Fresh build and audit evidence comes from the separate strict replay described in [README.md](README.md), not from those imported logs or this correspondence table.

Conventions: `V = EuclideanSpace ℂ ι` (228-dimensional); `E i` = joint eigenspace of sector `S(i+1)`;
`Aalpha α = α • QT + (1 - α) • HT`; `eigA α λ` = λ-eigenspace of `A(α)`; `eigAall λ` = λ-eigenspace of `A_18`.
The reader's projector `Q_(s+1)` is `Paper2.Q s`, distinct from the averaging
operator `Q`, which is `RubikSpectralCert.QT`.

Reader numbering: R1--R3 are Propositions 7.1--7.3; interpolation is
Theorem 7.4, the canonical quotient is Corollary 7.5, and the critical
spectra are Corollary 7.6. Lean declaration identifiers remain unchanged:
in particular, `Cor71.lean` and `cor_7_1_exact_rubik_collision_quotient`
correspond to the current Corollary 7.5.

| Paper statement | Lean declaration(s) | File |
|---|---|---|
| R1: `ρ(g)ᴴ = ρ(g⁻¹)` | `Paper2.rho_conjTranspose` | `Paper2/Hermitian.lean` |
| R1: `Q` Hermitian | `Paper2.QT_isHermitian` | `Paper2/Hermitian.lean` |
| R1: `H` Hermitian | `Paper2.HT_isHermitian` | `Paper2/Hermitian.lean` |
| R1: `[Q,H] = 0` | `RubikSpectralCert.QT_HT_comm`, `Paper2.QT_HT_commute` | vendored `Full.lean`, `Paper2/Hermitian.lean` |
| R1 bundled | `Paper2.R1_hermitian_commuting` | `Paper2/Hermitian.lean` |
| R2: nine P₉ dimensions | `RubikSpectralCert.joint_spectrum`, `Paper2.finrank_E` | vendored, `Paper2/Joint.lean` |
| R2: pairwise orthogonality | `Paper2.E_orthogonal`, `Paper2.E_orthogonalFamily`, `Paper2.E_iSupIndep` | `Paper2/Joint.lean` |
| R2: sum = full space, dim 228 | `Paper2.finrank_V`, `Paper2.finrank_iSup_E`, `Paper2.E_iSup_eq_top` | `Paper2/Joint.lean` |
| R2: internal direct sum | `Paper2.E_isInternal` | `Paper2/Joint.lean` |
| R2: no other joint pair | `Paper2.jointSpace_eq_bot_of_not_p9` | `Paper2/Joint.lean` |
| R2 bundled | `Paper2.R2_orthogonal_joint_decomposition` | `Paper2/Joint.lean` |
| R3: `A_18 = (2Q+H)/3` | `RubikSpectralCert.Aall_eq`, `Paper4.Aalpha_two_thirds` | vendored, `Paper4/Interp.lean` |
| Thm 7.4 / Thm 3.2 instance: eigenspace = colliding sectors | `Paper4.ker_Aalpha`, `Paper4.eigA_eq_collisionSpace`, `Paper4.eigA_eq_biSup` | `Paper4/Interp.lean`, `Paper4/Cor71.lean` |
| Thm 7.4, multiplicity form | `Paper4.finrank_eigA` | `Paper4/Interp.lean` |
| Corollary 7.5 | `Paper4.cor_7_1_exact_rubik_collision_quotient` | `Paper4/Cor71.lean` |
| Six-layer multiplicities 20, 2, 39, 26, 106, 35 | `RubikSpectralCert.census` (used inside Cor 7.5) | vendored `Full.lean` |
| Cor 7.6: α = 0 | `Paper4.alpha_spectrum_zero` | `Paper4/Spectrum.lean` |
| Cor 7.6: α = 1 | `Paper4.alpha_spectrum_one` | `Paper4/Spectrum.lean` |
| Cor 7.6: α = 2/7 | `Paper4.alpha_spectrum_two_sevenths` | `Paper4/Spectrum.lean` |
| Cor 7.6: α = 2/5 | `Paper4.alpha_spectrum_two_fifths` | `Paper4/Spectrum.lean` |
| Cor 7.6: α = 1/2 | `Paper4.alpha_spectrum_one_half` | `Paper4/Spectrum.lean` |
| Cor 7.6: α = 4/5 | `Paper4.alpha_spectrum_four_fifths` | `Paper4/Spectrum.lean` |
| Cor 7.6: α = 2/3 | `Paper4.cor_7_1_exact_rubik_collision_quotient` | `Paper4/Cor71.lean` |
| Thm 5.1 (1): pair counts 36 = 2 + 10 + 15 + 9 | `Paper4.thm_5_1_pair_counts` | `Paper4/Census.lean` |
| Thm 5.1 (2): interior critical set | `Paper4.thm_5_1_interior_critical_set` | `Paper4/Census.lean` |
| Collision formula (Thm 3.1) for pairs | `Paper4.collision_iff` | `Paper4/Census.lean` |
| Thm 5.1 (3): quotient classes, N_P, Δ_P, m_pair at 0, 2/7, 2/5, 1/2, 2/3, 4/5, 1 | `Paper4.thm_5_1_critical_quotient_data` | `Paper4/Census.lean` |
| Thm 5.1 (4): unique interior maximum at 2/3 | `Paper4.thm_5_1_unique_interior_maximum` | `Paper4/Census.lean` |
| Collision parameters in [0,1] are among the seven tabulated values | `Paper4.collision_param_mem_table` | `Paper4/Census.lean` |
| Corollary 5.2: weighted quotient at 2/3 | `Paper4.cor_5_2_weighted_quotient_two_thirds` | `Paper4/Census.lean` |
| Proposition 8.2: collision triangle and exact direct-support chain | `Paper4.thm_5_1_critical_quotient_data`; `Paper2.directEdge_iff`, `Paper2.exact_10_edge_direct_graph` | `Paper4/Census.lean`, `Paper2/Interface.lean`, `Paper2/DirectGraph.lean` |
| Shared EO support of S5 and S7 | `Paper2.exact_blockSupp_table`, `Paper2.mem_blockSupp_iff` | `Paper2/CommutatorSupport.lean` |

## Scope notes

- The P₉ census statements are exact finite statements over `ℚ`, checked by the kernel with `decide +kernel`
  (plain `decide` cannot reduce `ℚ` arithmetic in the kernel evaluator's default mode; `native_decide` is not used).
- Not formalized: the chamberwise branch-order table of §5, the rectangular control family (§4),
  the general Theorems 3.1/3.2 for arbitrary arrangements, primitivity of the joint projectors in `ℂ[Q,H]`,
  and the numerical content of §6.
- Proposition 8.2 is a manuscript consequence of the certified collision classification and
  Paper II's exact direct graph, not a separate named Paper IV declaration. The paper labels
  S5, S6, S7 correspond to Lean indices `4, 5, 6`. Unfolding `Paper2.DirectEdge` turns the
  absent `(4, 6)` edge into a zero block for every face-turn index `g : Fin 18`.
  The shared EO support does not decide a two-step projected product. No Paper III Lean
  package or new proof dependency is imported for this result.
- `Paper4/Spectrum.lean` locally disables the `unusedTactic`/`unreachableTactic` linters for generated
  `first | … | …` fallbacks; this does not affect the proofs or the axiom audit.
