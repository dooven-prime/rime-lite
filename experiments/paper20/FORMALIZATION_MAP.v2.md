# Paper XX v2.0 statement-to-source map

The reading manuscript is [Paper XX](../../papers/paper20/Paper%20XX.md).
This map summarizes the Lean companion. It does not replace the paper's
proof text or expand the formalized claim boundary.

| Manuscript statement | Lean source | Scope |
|---|---|---|
| Theorem 7.1: exact Rubik $S_1$ isolation, depth-two factor-zero, and all-finite-depth vanishing | `lean/Paper20/RubikS1Isolation.lean` | All routes entering or leaving $S_1$, including the 12 exact shared-carrier pairs. |
| Proposition 7.2: exact characterization of the 12 audited ordered pairs | `lean/Paper20/RubikS1Isolation.lean` | Exact physical-block support and direct-graph data from Paper II/III. |
| Proposition 7.2: $81=26+12+43$ ordered-pair partition and 38-pair all-depth zero closure | `lean/Paper20/RubikS1Isolation.lean` | The 43-pair residual set contains nine diagonal pairs (including $(S_1,S_1)$), 20 directed edges, and 14 overlapping distance-two pairs in the nontrivial component. |
| Exact depth-two activity of the 14 ordered pairs in $D_2^{\mathrm{act}}$ | `lean/Paper20/DistanceTwoActivity.lean` | One exact two-generator witness per pair, lifted from the integral `cp`, `ep`, or `eo` block certificate to the full 228-dimensional product. |
| Corollary 7.3: exact finite endpoint-activity census and the 14 active distance-two witnesses | Assembled from `Paper2.Q_ne_zero`, Paper II exact direct graph, `lean/Paper20/DistanceTwoActivity.lean`, and `Paper20.all_38_null_pairs_all_depth_zero` | The 81 ordered pairs split as $81=9+20+14+38$, with endpoint depths $\widehat D_{\mathrm{act}}=0,1,2,\infty$. The ordinary distance-two relation has 24 ordered pairs; the remaining 10 are both orientations of the five Paper III obstruction pairs. |
| Theorem 3.2: sector-return span criterion and depth-space inclusion | `lean/Paper20/SectorReturn.lean` | A nonzero return combination extends every nonzero routed product and yields $\mathcal C_d(i,j)\subseteq\mathcal C_{d+1}(i,j)$. |
| Theorem 7.4: exact Rubik depth profiles and active-pair counts | `lean/Paper20/SectorReturn.lean` | Half-turn returns give $\mathcal C_d(i,j)\ne\{0\}$ if and only if $d\ge\widehat D_{\mathrm{act}}(i,j)$, and $|\mathcal R_d|=9,29,43$ for $d=0$, $d=1$, and $d\ge2$. |

`lean/Paper20AxiomAudit.lean` audits 51 declarations using only
`propext`, `Classical.choice`, and `Quot.sound`. The general carrier
factorization, arbitrary-cut image--kernel criterion, and survivor recursion
are proved in the manuscript. The formalized results establish endpoint-level
finite activity for all 43 residual pairs: nine diagonal pairs at depth 0,
20 directed edges at depth 1, and the 14 pairs in $D_2^{\mathrm{act}}$ at depth 2.
Together with all-depth vanishing for the other 38 pairs, this gives
$81=9+20+14+38$. Half-turn returns then determine every later depth.
