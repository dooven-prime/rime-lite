# Paper XIX statement-to-source map

The mathematical manuscript is [Paper XIX](../../papers/paper19/Paper%20XIX.md).
The Lean companion checks the finite projector identities and the exact
rational Rubik transport and Markov data used there.

| Manuscript scope | Lean source | Formalization boundary |
|---|---|---|
| Section 2: projector aggregation, sector leakage, and commutator energy | `TransportCoarseGraining/Abstract.lean` | General finite-dimensional identities over the stated scalar fields. |
| Sections 3–4: exact sector transport weights and collision classification | `TransportCoarseGraining/RubikWeights.lean`, `TransportCoarseGraining/RubikEnergy.lean` | Exact representation data, rational weights, support, and collision parameters. |
| Sections 5–6: affine energy, minimizer, and six-layer quotient | `TransportCoarseGraining/RubikEnergy.lean`, `TransportCoarseGraining/TransportMarkov.lean` | Exact energy polynomial, quotient weights, and mass ratios. |
| Section 7: reversible chain and two-step Gram defect | `TransportCoarseGraining/TransportMarkov.lean` | The generic reversible identity is checked over rational finite data; the Rubik trace, diagonal values, zero row sums, and maximal-rank result are checked exactly. |
| Figure 1 | Presentation only | The figure illustrates the six-layer internalization and the residual $E=(I-P)KJ$. It is not a separate certificate. |

The manuscript's real weighted-inner-product formulation of the generic Markov
identity is given in full in the text. The three-step block expansion in
Section 8 is a direct manuscript proof and is outside the Lean audit. The
scalar chain records sector-projected transport and does not formalize the
matrix-valued group-word products studied in Papers III and XX.

The $S_2\to S_4$ comparison in Section 7.1 is an exact rational calculation
from the matrix $W$, paired with the Paper III block-support obstruction and
the Paper XX all-depth formulation. It is stated as a cross-paper consequence
in the manuscript and is not a separate Lean declaration in this companion.

The package README records the pinned Lean build, exact finite control, and
axiom audit. The project audit covers 116 declarations and reports only
`propext`, `Classical.choice`, and `Quot.sound`.
