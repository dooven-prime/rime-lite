---
header-includes:
  - \usepackage{needspace}
---

# Endogenous Spectral Frames and Exact Routed-Incidence Laws

**WuJun Chen**

Independent Researcher

## Abstract

For eight Rubik quarter turns on two specified axes, the canonical
nine-sector frame gives a uniform routed-zero rate of $2/9$. Recomputing
the spectral frame from the same generators changes the rate to $17/26$.
An exact calculation over $\mathbb Q(\zeta_3,\sqrt5)$ shows that every
ordered pair in the seven-sector frame has 26 supported sector triples,
with strictly nested survival sets of sizes 2, 12 and 20 for
perpendicular, opposite and identical faces, respectively. The three
sets give an explicit zero rate for sector-independent pair weights.
For identical independent draws, uniform face weights attain its
maximum. An irrational projector overlap shows that neither frame
refines the other.

**Keywords:** routed incidence; spectral projectors; carrier decomposition;
Rubik representation; rank protection

## 1. Two Protocols for Generator Restriction

Let $\rho$ be the 228-dimensional cubie representation of [1], with
corner permutation (CP), edge permutation (EP), corner orientation (CO)
and edge orientation (EO) carriers. The core matrices have sizes 8, 12,
8 and 12, with multiplicities 8, 12, 1 and 1, respectively. The labelled
generators are indexed by $(a,s,t)$, with axis $a\in\{0,1,2\}$, side
$s\in\{-1,1\}$ and turn $t\in\{-1,1,2\}$. A quarter turn has $t=\pm1$.
For each generator put

$$X_g=(\rho(g)-\rho(g)^*)/2.$$

A half turn has zero skew part. In a complete orthogonal projector
family $\{P_i\}$, a route $(i,k,j,g,h)$ is supported if $i\ne k$,
$k\ne j$, and both legs $P_iX_gP_k$ and $P_kX_hP_j$ are nonzero. Its
product is $P_iX_gP_kX_hP_j$. A supported route *survives* if this
product is nonzero. The endpoints $i$ and $j$ may coincide.

Fix the eight quarter turns $F$ on axes 0 and 2. In the *fixed* protocol,
keep the nine canonical joint quarter-turn and half-turn projectors
of [1]. Theorem 7.4 of [1] gives 18 supported triples and four zero
triples for every ordered quarter-turn pair, so the zero rate on $F$
is still $2/9$. In the *endogenous* protocol, use the spectral projectors of

$$S=\sum_{g\in F}\rho(g).$$

Inverse closure makes $S$ Hermitian, and there is no half-turn operator
used in the restricted frame. The two protocols differ only in the
choice of projectors. We compute the full survival sets in the
endogenous frame and compare the two projector families by their
overlap matrix.

## 2. Exact Seven-Sector Frame

The generators and projectors preserve the four carriers, so a route
vanishes exactly when its products vanish on every carrier [1, Theorem
6.2]. If the two legs have disjoint carrier supports, the zero is
*carrier-forced*. Otherwise, a zero means that in every common carrier
the image of the right leg lies in the kernel of the left leg.

\Needspace{12\baselineskip}

**Proposition 2.1 (restricted spectrum).** The eigenvalues of $S$, in descending order, and their multiplicities are

| Sector | Eigenvalue | CP | EP | CO | EO | Total dimension |
|---|---:|---:|---:|---:|---:|---:|
| $T_0$ | 8 | 8 | 12 | 0 | 1 | 21 |
| $T_1$ | $5+\sqrt5$ | 0 | 24 | 0 | 2 | 26 |
| $T_2$ | 6 | 16 | 60 | 3 | 5 | 84 |
| $T_3$ | 4 | 16 | 12 | 2 | 1 | 31 |
| $T_4$ | $5-\sqrt5$ | 0 | 24 | 0 | 2 | 26 |
| $T_5$ | 2 | 16 | 12 | 3 | 1 | 32 |
| $T_6$ | 0 | 8 | 0 | 0 | 0 | 8 |

We write $T_i$ for the orthogonal projector onto the corresponding
sector. The carrier columns include their multiplicities.

**Proof.** For each core, put one nonzero entry in column $x$, in the row
specified by the generator's permutation of $x$. Its value is $1$ in
CP and EP, $\zeta_3^{\delta(x)}$ in CO and $(-1)^{\delta(x)}$ in EO,
using the generator tables accompanying [1]. With these matrices
the polynomial identity

$$S(S-2I)(S-4I)(S-6I)(S-8I)((S-5I)^2-5I)=0$$

is verified entrywise on each core. For each listed eigenvalue
$\lambda_i$, form

$$N_i=\prod_{j\ne i}(S-\lambda_j I),\qquad d_i=\prod_{j\ne i}(\lambda_i-\lambda_j).$$

The seven roots are distinct, and the spectral theorem gives
$T_i=N_i/d_i$. Compute with integer coefficients in the basis
$(1,\zeta_3,\sqrt5,\zeta_3\sqrt5)$, reducing by
$\zeta_3^2+\zeta_3+1=0$ and $(\sqrt5)^2=5$. The two quadratic fields
are distinct, so this basis gives an exact zero test. The calculation
checks $N_i^2=d_iN_i$, Hermitian symmetry and pairwise orthogonality.
On each core the trace $\operatorname{tr}(N_i)/d_i$ equals the
computed rank. Multiplying the CP and EP core ranks by 8 and 12
gives the table. Every displayed eigenspace is nonzero and their
dimensions sum to 228. $\square$

## 3. Exact Face-Pair Classification

Two generators have identical faces if their axis and side agree,
opposite faces if their axes agree and sides differ, and perpendicular
faces if their axes differ. Since $X_{g^{-1}}=-X_g$, it suffices to use
one representative for each face and check the sixteen ordered pairs.

**Theorem 3.1 (nested survival law).** For every ordered generator pair in $F$, the supported triples are the length-two walks in the undirected sector graph with edges

$$\{1,2\},\ \{2,3\},\ \{2,4\},\ \{2,5\},\ \{3,5\}.$$

There are 26 such walks. Write $\mathcal L_\perp,\mathcal L_{\rm opp},\mathcal L_{\rm same}$ for their surviving subsets under the respective face relations. Then

$$
\begin{gathered}
\mathcal L_\perp\subsetneq\mathcal L_{\rm opp}\subsetneq\mathcal L_{\rm same},\\
(|\mathcal L_\perp|,|\mathcal L_{\rm opp}|,|\mathcal L_{\rm same}|)=(2,12,20).
\end{gathered}
$$

\Needspace{10\baselineskip}

The exact support partition is as follows, with triples written in the order $(i,k,j)$.

| Survival condition | Triples |
|---|---|
| All three relations | $(2,3,2),(5,3,5)$ |
| Identical or opposite faces only | $(2,1,2),(2,4,2),(2,5,2),(2,5,3),(3,2,3)$ |
| | $(3,2,5),(3,5,2),(3,5,3),(5,2,3),(5,2,5)$ |
| Identical faces only | $(1,2,1),(1,2,3),(1,2,4),(3,2,1)$ |
| | $(3,2,4),(4,2,1),(4,2,3),(4,2,4)$ |
| Never, disjoint carrier support | $(1,2,5),(4,2,5),(5,2,1),(5,2,4)$ |
| Never, within-carrier incidence | $(2,3,5),(5,3,2)$ |

Consequently the number of zeros per pair and the mechanism split are

| Face relation | Supported | Nonzero | Carrier-forced zero | Within-carrier zero | Zero fraction |
|---|---:|---:|---:|---:|---:|
| Identical | 26 | 20 | 4 | 2 | $3/13$ |
| Opposite | 26 | 12 | 4 | 10 | $7/13$ |
| Perpendicular | 26 | 2 | 4 | 20 | $12/13$ |

**Proof.** In each core $c$, compute
$$
A_{ik,g}^{(c)}
=N_i^{(c)}(\rho_c(g)-\rho_c(g)^*)N_k^{(c)}
\qquad(i\ne k).
$$
This is $2d_id_k$ times the corresponding core of $T_iX_gT_k$.
Fraction-free elimination in the integral basis of Section 2 gives
the leg ranks. A row update $v\mapsto pv-qu$ with nonzero pivot $p$
and pivot row $u$ preserves rank over the fraction field, as does
division by nonzero integer content.

For each pair and triple, support requires each leg to be nonzero
in some core; the two carrier supports need not overlap. On their
common nonzero cores, test
$A_{ik,g}^{(c)} A_{kj,h}^{(c)}$ for coefficientwise vanishing. The
omitted denominator is nonzero, so these tests decide the full
product. Comparing the resulting sets for the sixteen face pairs
gives the graph and every entry of the survival partition above.
The support graph has degrees $0,1,4,2,1,2,0$, so the number of walks
is the sum of their squares, 26. Inverting either turn preserves
the support and survival sets and the carrier mechanism.
$\square$

**Corollary 3.2 (uniform incidence).** Counting inverse choices, there
are 16 identical-face, 16 opposite-face and 32 perpendicular-face
pairs. Their 1664 supported routes consist of 576 survivors, 256
carrier-forced zeros and 832 within-carrier zeros. Thus

$$\frac{1088}{1664}=\frac{17}{26}=\frac2{13}+\frac12.$$

On the same alphabet the canonical fixed-frame rate is $256/1152=2/9$
[1]. The equal carrier-forced counts do not identify corresponding
routes across the frames.

\Needspace{11\baselineskip}

**Corollary 3.3 (weighted incidence).** Retain the seven-sector frame
and assign sector-independent weights $w_{g,h}\ge 0$ with total mass
$W>0$. Write $W_{\rm same}, W_{\rm opp}, W_\perp$ for the masses of the
three relations. The weighted zero rate is

$$\frac{6W_{\rm same}+14W_{\rm opp}+24W_\perp}{26W}.$$

The carrier-forced fraction is $2/13$. Arbitrary correlated weights
give the whole interval $[3/13,12/13]$ by mixing the per-pair rates.

**Corollary 3.4 (identical independent sampling).** If $g,h$ are drawn
independently from the same distribution, the maximum is $17/26$, attained
exactly by uniform face probabilities. A single face attains the minimum
$3/13$. The split between inverse directions on a face is immaterial.

**Proof.** Let $p_f$ be the face probabilities and $x$ the mass of one
axis. With $q=\sum_f p_f^2$ and $u=2x(1-x)$, the same-, opposite- and
perpendicular-face probabilities are $q,1-q-u,u$. The numerator is
$14-8q+10u$. Squaring the two probabilities on each axis gives
$q\ge(x^2+(1-x)^2)/2=(1-u)/2$, with equality for equal weights within
each axis. Since $u\le 1/2$, the numerator is at most $10+14u\le 17$,
with equality precisely when all four probabilities are equal.
The lower bound is the smallest per-pair rate. $\square$

## 4. Rank Protection

For a supported route through $\operatorname{im} T_k$ of dimension $m_k$,
write $A=T_iX_gT_k$ and $B=T_kX_hT_j$. None of the 1664 routes has
$\operatorname{rank}A=m_k$ or $\operatorname{rank}B=m_k$, the two
full-middle-rank protection conditions of [1]. Nevertheless, Sylvester's
rank inequality gives
$$
\operatorname{rank}(AB)
\ \ge\ \operatorname{rank}A+\operatorname{rank}B-m_k.
$$
The computed leg ranks make this lower bound positive on exactly 64
routes, all on $(2,3,2)$, with ranks 22 and 22 and middle dimension 31.
Applying the inequality on each carrier also detects exactly these 64
routes. The other universally surviving triple, $(5,3,5)$, is not
certified by either rank-sum test.

\Needspace{30\baselineskip}

## 5. Exact Non-Refinement

Let $Q_1,\ldots,Q_9$ denote the canonical joint projectors in the order
of [1]. The overlap $M_{ij}=\operatorname{tr}(Q_iT_j)$ has row and
column marginals equal to sector dimensions [1, Theorem 7.2]. To compute
it, form each $Q_i$ as the product of the two Lagrange projectors for its
canonical eigenvalue pair. On each core, evaluate
$\operatorname{tr}(Q_i N_j)/d_j$ and sum with the carrier multiplicities.
This gives the table, where $a=13+(26/5)\sqrt5$ and $b=13-(26/5)\sqrt5$.

| | $T_0$ | $T_1$ | $T_2$ | $T_3$ | $T_4$ | $T_5$ | $T_6$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $Q_1$ | 20 | 0 | 0 | 0 | 0 | 0 | 0 |
| $Q_2$ | $8/9$ | 0 | 1 | 0 | 0 | $1/9$ | 0 |
| $Q_3$ | 0 | $a$ | 13 | 0 | $b$ | 0 | 0 |
| $Q_4$ | 0 | 0 | 13 | 0 | 0 | 13 | 0 |
| $Q_5$ | $1/9$ | 0 | 0 | 0 | 0 | $8/9$ | 0 |
| $Q_6$ | 0 | $b$ | 13 | 0 | $a$ | 0 | 0 |
| $Q_7$ | 0 | 0 | 44 | 22 | 0 | 0 | 0 |
| $Q_8$ | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| $Q_9$ | 0 | 0 | 0 | 9 | 0 | 18 | 0 |

**Proposition 5.1 (Non-Refinement).** The two projector families do
not commute and neither refines the other.

**Proof.** The entry $M_{3,1}=a$ is irrational. If $Q_3$ and $T_1$ commuted, their product would be an orthogonal projector, whose trace is an integer. Thus these projectors do not commute. Either orthogonal refinement would imply commutation of every cross-frame pair, a contradiction. $\square$

For contrast, a genuine orthogonal refinement $Q_i=\sum_\alpha R_{i,\alpha}$
satisfies

$$\|Q_iXQ_kYQ_j\|_F^2=\sum_{\alpha,\gamma}\left\|\sum_\beta R_{i,\alpha}XR_{k,\beta}YR_{j,\gamma}\right\|_F^2.$$

Distinct endpoint blocks are Frobenius-orthogonal. Vanishing of every
fine route therefore implies vanishing of the coarse route; cancellation
among intermediate refinements with the same endpoints can obstruct the
converse.

## 6. Conclusion

The two protocols have the same number of carrier-forced zeros. The
extra zeros in the endogenous count come from within-carrier products.
For this alphabet the zero rate thus depends on the projectors as well
as the generators. The certificate accompanying this note gives the
exact core calculation for the specified family. The wider census [2]
is separate.

## References

1. W. Chen, *Incidence Geometry of Projected Operator Composition: Rank Protection, Carrier Incidence, and the Exact* $2/9$ *Law*, RIME Paper VII, v3.0 (2026). [10.5281/zenodo.25708565](https://doi.org/10.5281/zenodo.25708565).
2. RIME project, *Routed-Incidence Profiles Under Generator Restriction and Frame Change*. [Historical source snapshot](https://github.com/dooven-prime/rime-lite/tree/be455ee1453593c63ce8b08cffeaacbb6edb3f1f/experiments/exploratory/structural_functionals/incidence_profiles).
