# Paper XXI v2.0 — Formalization Map

Toolchain: `leanprover/lean4:v4.33.0`, Mathlib rev `db584cd6d46c92f209a44c0f1c829460d327499d`.
Build and audit: [Lean replay instructions](lean/README.md). The 38 v2.0
declarations listed in [`Paper21AxiomAudit.lean`](lean/Paper21AxiomAudit.lean)
are checked for dependencies on `propext`, `Classical.choice`, and `Quot.sound`
only. This audit does not include the v1.0 finite computations.

The [v1.0 formalization manifest](lean/formalization-manifest.json) records
the inherited proof sources and locks. The historical replay uses
`lakefile.toml` at `paper21-v1.0`; v2.0 uses `lakefile.v2.toml`.

| Manuscript Item | Status | Lean Module & Declaration(s) | Notes / Boundary |
|---|---|---|---|
| **Def. 2.1** Supported routes, routed product `T_{w,s}`, `T_{w,s} = 0 ↔ Surv_F(w,s) = ∅` | **Lean 4 (v2.0)** | `Paper21/Core.lean`: `SupportedPath`, `supportedPath_iff_step_supported`, `Surv`, `routedProduct`, `endpointProduct`, `routedProduct_apply_basisVec`, `routedProduct_eq_zero_iff` | Holds over every field `F` (finite and `ℚ`); `evalGen_eq_evalGenerator` bridges to v1.0 `evalGenerator`. |
| **Lemma 2.2** Support matrix and `B_d = 3^d F_{d+3}` | **Lean 4 (v1.0 + v2.0)** | v1.0: `FiniteFieldRouteProfiles.lean` (`boolean_candidate_count_eq`); v2.0: `Paper21/IntegralPoles.lean` (`card_supportedPaths`, `card_supportedRoutes`) | Pure-kernel proof without `native_decide` in v2.0. |
| **Example 2.3** `𝔽_5`, `w=(S,R,S)`, `s=0101` counterexample | **Lean 4 (v2.0)** | `Paper21/Core.lean`: `example23Word`, `example23Path`, `example23_witness` | Proves supported, `Surv = ∅`, `routedProduct = 0`, `endpointProduct e_∞ = e_1`, `endpointProduct ≠ 0`. |
| **Theorem 3.1** Arbitrary-depth prefix-pole criterion | **Lean 4 (v2.0)** | `Paper21/Core.lean`: `prefixPole`, `forcedIdx`, `forbiddenIdx`, `theorem3_1_surv_eq_inter`, `theorem3_1_forced_nonempty`, `theorem3_1_forced_empty` | Full intersection formula and both alternatives (`I_0 ≠ ∅` and `I_0 = ∅`). |
| **Section 3.1** Integral `SL_2(ℤ)` lifts, primitive pole vectors, determinant collision criterion, subword identity | **Lean 4 (v2.0)** | `Paper21/IntegralPoles.lean`: `liftMat`, `prefixMat`, `det_prefixMat`, `poleVec`, `poleVec_coprime`, `poleVec_cast_ne_zero`, `evalPrefix_eq_evalMat`, `prefixPole_eq_projOfVec`, `prefixPole_eq_iff_det_eq_zero`, `subword_entry21_eq_neg_poleDet` | Holds over every field `F`. |
| **Proposition 3.2** Characteristic-zero generic profile & count `|𝒵_d^{gen}| = 3^d F_{d+3} - ∑(c(w)+1)` | **Lean 4 (v2.0)** | `Paper21/IntegralPoles.lean`: `consecutive_poles_ne`, `genericZeroRoutes`, `distinctRatPoleCount`, `proposition3_2_generic_zero_count` | Exact finite-sum identity over `ℚ`. |
| **Theorem 4.1** Sharp stability `𝒵_d(F) = 𝒵_d^{gen}` iff `p ∉ E_d` and `q+1 > c_max(d)` | **Lean 4 (v2.0)** | `Paper21/Stability.lean`: `detSpectrum`, `exclPrimes`, `zeroRoutesFin`, `theorem4_1_stability`; `Paper21/SharpStability.lean`: `cMax`, `exclPrimes_necessary`, `sharp_stability`, `sharp_stability_of_card_gt_depth` | The older sufficient test `|F| > d` is recovered as a corollary of `c_max(d) ≤ d+1`. |
| **Corollary 4.2** Nested exclusion sets `D_d ⊆ D_{d+1}`, `E_d ⊆ E_{d+1}` | **Lean 4 (v2.0)** | `Paper21/Stability.lean`: `corollary4_2_detSpectrum_mono`, `corollary4_2_exclPrimes_mono` | Holds for all `d : ℕ`. |
| **Corollary 4.3** Nontrivial extensions: `𝒵_d(F) = 𝒵_d^{gen}` iff `p ∉ E_d` whenever `|F| > p` | **Lean 4 (v2.0)** | `Paper21/SharpStability.lean`: `prefixPole_mem_primeProjPoints`, `cMax_le_ringChar_succ`, `nontrivial_extension_stability` | Prefix poles lie in the prime projective line, so `p ∉ E_d` forces `c_max(d) ≤ p+1`. |
| **Corollary 4.4** Nontrivial extensions of one characteristic share the same labelled profile at every depth | **Manuscript proof** | Outside Lean closure | Pole comparisons depend only on the characteristic; the all-finite itinerary survives once the field is larger than the prime field. |
| **Theorem 5.1** Depth-two profile (`14 / 45` for `q ≥ 3`) | **Lean 4 (v1.0)** | `FiniteFieldRouteProfiles.lean`: `finite_field_depth_two_semantic_classification` (vendored verbatim) | Exact set equality + count. |
| **Theorem 5.2** Depth-three shape criteria (all 8 shapes) | **Lean 4 (v1.0)** | `FiniteFieldRouteProfiles.lean`: `route_0101_realized_iff` … `route_1111_realized_iff` (vendored verbatim) | All 8 supported depth-three shapes. |
| **Theorem 5.3** Depth-three count `115 + 1_{char=2} + 19·1_{q=2} + 1_{q=3}` | **Lean 4 (v1.0)** | `FiniteFieldRouteProfiles.lean`: depth-three characteristic-aware count theorems (vendored verbatim) | Includes `𝔽_2`, `𝔽_3`, char 2 `q ≥ 4`, odd char `q ≥ 5`. |
| **Proposition 6.1** Survivor-subset automaton & `2 + 2^q` state bound | **Lean 4 (v2.0)** | `Paper21/AutomatonAndDeficit.lean`: `SurvivorState`, `card_survivorState`, `proposition6_1_reachable_bound`, `proposition6_1_stateSet_eq_image`, `proposition6_1_nonzero_iff` | Exact state-space cardinality `2 + 2^q`, inductive image invariant, nonzero iff nonempty. |
| **Corollary 6.2** Matrix-power counting (`B_d, N_d(F), Z_d(F)`) | **Lean 4 (v2.0)** | `Paper21/AutomatonAndDeficit.lean`: `transMat`, `walk_count_eq_vecMul_pow`, `corollary6_2_candidate_count`, `corollary6_2_nonzero_count`, `corollary6_2_zero_count` | Formal power-series rationality `u_F(I - zM_F)^{-1}n_F` and `(2+3z)/(1-3z-9z^2)` remain prose proofs. |
| **Theorem 7.1** Pole counts from non-returning walks and `N^{gen}(z)` | **Lean 4 (v2.0)** for the finite identities; generating-function passage remains manuscript | `Paper21/ReturnWordCount.lean`: `avoidCount`, `returnCount`, `sum_distinctRatPoleCount_eq_avoid`, `generic_nonzero_count_eq_avoid`, `last_return_decomposition` | Lean proves `∑_w c(w) = ∑_k 3^{d-k} a_k` and `∑_j r_j a_{k-j} = 3^k`. The series identity `R(z)A(z)=1/(1-3z)` is the generating-function form of the last-return count. The three-path replay remains a computational certificate. |
| **Theorem 7.2** Subtree return series `H(z)` | **Manuscript proof** | Outside Lean closure | Calkin–Wilf triangle tree and the quadratic branch `H(0)=1`. |
| **Theorem 7.3** Core return series `R(z)` and `Z^{gen}(z)` | **Manuscript proof**; finite coefficients checked by replay | `generic_series_replay.py` | Algebraic series, walk DP, and prefix-pole enumeration. |
| **Theorem 7.4** Non-rationality of the generic series | **Manuscript proof** | Outside Lean closure | Discriminant not a square; fractional-linear passage from `H` to `R`. |
| **Theorem 7.5** `N_d^{gen} ∼ (5/54) d 3^d` | **Manuscript proof** | Outside Lean closure | Escape probability `5/54` and Cesàro averaging. |
| **Corollary 7.6** Two-term generic asymptotic with exponentially small normalized error | **Manuscript proof** | Outside Lean closure | Taylor expansion at `z = 1/3` and Cauchy's coefficient estimate. |
| **Section 8** Complement defect-update equivalence with Paper XXII | **Lean 4 (v2.0)** | `Paper21/AutomatonAndDeficit.lean`: `allFiniteNext`, `defectUpdate`, `section7_defect_update_eq_compl` | Holds over every field `F` (finite fields and `ℚ`). |
| **Section 9** Computational artifacts: depth 1–10 `D_d`/`E_d` table and generic-series check | **Python replay (v1.0 + v2.0)** | Outside Lean closure | v1.0 route-profile evidence retained; v2.0 generic counts in `results/generic_series_v2.json`. |
