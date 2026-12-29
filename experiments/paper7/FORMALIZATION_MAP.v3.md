# Paper VII v3.0 statement-to-source map

The reading manuscript is [Paper VII](../../papers/paper7/Paper%20VII.md).
This map summarizes the Lean companion and the exact certificate. It does not
replace the paper's proof text or expand the formalized claim boundary.

The geometric dimension formulae and the Lean arithmetic identities are
distinct. The manuscript proves the dimensions of the actual rank strata.
Lean defines the same displayed expressions as natural numbers and checks the
corresponding arithmetic relations. It does not construct the algebraic
varieties $I_r$, $I_{r,s}$, or the structured carrier-rank strata.

| Result | Proof range |
|---|---|
| Actual rank-stratum geometric dimension formulae | Paper proof |
| Dimension and codimension arithmetic | Lean |
| Image--kernel criterion | Lean |
| Rank protection | Lean, except the singular-value quantitative bound |
| Concrete Rubik route zero and nonzero classification | Lean |

| Manuscript statement | Source | Scope |
|---|---|---|
| Theorem 3.1: image--kernel criterion | `lean/Paper7/Abstract.lean` | $AB=0$ if and only if $\operatorname{im}B\subseteq\ker A$. |
| Theorem 4.1, Theorem 4.2, Corollary 4.3, Corollary 4.4 | `lean/Paper7/Abstract.lean` | Natural-number dimension and codimension arithmetic. `dimIr` and `codimIr` are defined expressions, and `dim_add_codim_I_r` proves $\operatorname{dimIr}+\operatorname{codimIr}=mn+np$. |
| Theorem 5.1: left and right rank protection | `lean/Paper7/Abstract.lean` | Kernel and range forms. The singular-value Frobenius bounds remain prose. |
| Theorem 6.2--6.4 and Corollary 6.5 | `lean/Paper7/Abstract.lean` | Carrier product decomposition, structured rank-sum arithmetic, and the diagonal pullback counterexample. |
| Proposition 7.1, Theorem 7.2, Theorem 7.3 | `lean/Paper7/Abstract.lean` | Transported-frame covariance, overlap mass, and refinement aggregation. |
| Theorem 7.4: exact fixed-frame $2/9$ law | `lean/Paper7/RubikSkew.lean`, `lean/Paper7/RubikSkewData.lean`, `lean/Paper7/RubikCensus.lean` | Canonical nine-sector Rubik frame: six half-turn zeros, eight-edge skew support, 576 carrier zeros, 2,016 nonzero routes, and the subset counts $18q^2$, $4q^2$, $14q^2$. |
| Corollary 7.5: weighted $2/9$ law | `lean/Paper7/RubikCensus.lean` | `rubik_weighted_two_ninths` proves the finite-sum identity for natural-number weights `Fin 18 -> Fin 18 -> Nat`, with positive total quarter-turn mass. The extension to arbitrary nonnegative real weights is the paper's distributivity proof, not a declared Lean result. |
| Complete 63-family and 19-orbit census | `lean/Paper7/RubikCensus.lean` | Companion finite census. Every active family has the same exact $2/9$ rate. |
| Five exact integer worked examples | `lean/Paper7/Abstract.lean` | Companion rank-protection classes. |
| Exact `protected = 0` and the `axes02_qt` seven-sector spectrum | `exact/exact_rubik_two_ninths.py` | Arbitrary-precision $\mathbb Z[\zeta_3]$ certificate. |
| Endogenous routing rates, `complex128` residuals, and the finite Lie atlas | retained `results/` records | Computational observations only. |

`lean/Paper7AxiomAudit.lean` audits 53 declarations using only
`propext`, `Classical.choice`, and `Quot.sound`. Proposition 3.2 remains a
prose theorem. Endogenous-frame routing rates are not promoted to exact
certificates.

The finite nonzero-entry checks in the proof of Theorem 7.4 correspond to
`cp_72_face_routes_nonzero` and `ep_432_face_routes_nonzero` in
`RubikCensus.lean`. They are combined by
`face_route_nonzero_of_not_canon`; generator inversion then reduces every
signed quarter-turn pair to these face-pair checks. The audited public
statement is `rubik_supported_route_zero_iff`.
