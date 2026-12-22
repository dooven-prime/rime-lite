# Support-Graph Reachability and Matrix-Composition Obstructions

### Image--Kernel Mismatch with a Rubik-Cube Case Study

**WuJun Chen**

Independent Researcher

*RIME Paper III, version 3.0. Image--kernel criteria for projected composition,
all-length physical-block obstructions, and an exact finite Rubik case study.*

***

## Abstract

A sector support graph records which projected generator blocks are nonzero,
but a path need not yield a nonzero projected product. We separate these
relations through the exact criterion $AB=0$ if and only if
$\operatorname{im}B\subseteq\ker A$, together with sufficient conditions for
nonzero composition. A common invariant physical-block decomposition gives
a structural obstruction at every finite length: inserted sector projectors
cannot connect endpoints with disjoint block support. In the canonical
228-dimensional Rubik representation, the nine joint-spectral sectors have
exactly ten off-diagonal direct edges. Among the 13 unordered pairs with
disjoint physical-block support, five have shortest graph distance two, four
have distance three, two have distance four, and two are disconnected. Every
projected composition between the 11 graph-reachable pairs nevertheless
vanishes. The five distance-two pairs give six unoriented routes because one
pair has two intermediate sectors. These results distinguish Boolean
incidence from compatible linear propagation; the finite census concerns
disjoint-support endpoints, not all possible image--kernel obstructions.

**Keywords:** projected matrix composition; support graph; image--kernel
incidence; orthogonal projectors; block-preserving representation; Rubik group.

***

## Introduction

Sectorized operator analysis frequently begins with a family of orthogonal projectors

$$
I=\sum_{i\in\mathcal I}Q_i,
\qquad
Q_iQ_j=\delta_{ij}Q_i,
$$

and a unitary action $\rho:G\to U(V)$. For every declared generator $g$, define the transport blocks

$$
T_{ij}(g)=Q_i\rho(g)Q_j.
$$

The direct support relation $j\to i$ is present when one of these blocks is nonzero. This relation is useful: it records exactly where a single generator fails to preserve the chosen sectorization. It does not, however, retain the images and kernels of the nonzero blocks.

This loss of information matters under composition. Given nonzero blocks

$$
Q_k\rho(g_1)Q_j\ne0,
\qquad
Q_i\rho(g_2)Q_k\ne0,
$$

the graph contains a path $j\to k\to i$. The corresponding operator is

$$
Q_i\rho(g_2)Q_k\rho(g_1)Q_j.
$$

The product can vanish if the first step lands entirely within directions
annihilated by the second. Thus, for a fixed sectorization and declared
generator set, Boolean support-graph reachability overapproximates
projected-composition reachability defined by compatible ordered generator
tuples.

The general results concern finite-dimensional complex Hilbert spaces and
fixed families of sector projectors and transport maps. We first identify
the image--kernel datum missing from direct support, then show that a shared
physical-block decomposition obstructs composition at every finite length.
The exact Rubik sectorization of Papers I and II \cite{paper1,paper2}
provides a concrete distance census in which graph-reachable endpoints remain
operator-inaccessible.

## Notation {.unnumbered}

| Symbol | Meaning |
|---|---|
| $V$ | finite-dimensional complex Hilbert space |
| $\rho:G\to U(V)$ | declared transport representation |
| $S\subset G$ | finite nonempty generator set; inverse-closed in the Rubik case |
| $Q_i$ | orthogonal projector onto sector $V_i=\operatorname{im}Q_i$ |
| $T_{ij}(g)$ | direct transport block $Q_i\rho(g)Q_j$ |
| $K^S_{ij}$ | $\max_{g\in S}\lVert T_{ij}(g)\rVert_F$ |
| $\mathcal G_S$ | directed support graph of the direct blocks |
| $C_{ikj}(g_2,g_1)$ | projected two-step composition $Q_i\rho(g_2)Q_k\rho(g_1)Q_j$ |
| $\mathcal G^{(2)}_{\mathrm{comp}}$ | two-step composition graph |
| $\mathcal O^{(2)}_{\mathrm{wit}}$ | witness-level image--kernel obstruction tuples |
| $\mathcal O^{(2)}_{\mathrm{path}}$ | path-level triples whose every declared two-step product vanishes |
| $\Pi_b$ | orthogonal projector onto physical block $V_b$ |
| $\operatorname{BlockSupp}(Q_i)$ | blocks on which $Q_i$ has nonzero restriction |

***

## Sector Transport and the Support Graph

### Sectorization

Let $V$ be finite dimensional and let $\{Q_i\}_{i\in\mathcal I}$ be a complete orthogonal sectorization:

$$
Q_i=Q_i^\dagger=Q_i^2,
\qquad
Q_iQ_j=0\ (i\ne j),
\qquad
\sum_iQ_i=I.
$$

We do not assume that $Q_i$ commutes with $\rho(G)$. Indeed, non-invariance is
the source of off-diagonal direct transport.

### Support Graph

**Definition 2.1 (Direct support graph).** \label{def:paper3-support-graph}
For a declared generator set $S$, the directed support graph $\mathcal G_S$ has vertex set $\mathcal I$ and edge

$$
j\longrightarrow i
\quad\Longleftrightarrow\quad
T_{ij}(g)=Q_i\rho(g)Q_j\ne0
\text{ for some }g\in S.
$$

The associated weighted support matrix is

$$
K^S_{ij}=\max_{g\in S}\lVert Q_i\rho(g)Q_j\rVert_F.
$$

When $S=S^{-1}$ and $\rho$ is unitary, $K^S$ is symmetric, although the
block-level definition remains directed. The distance census below uses
off-diagonal edges; loops do not change distances between distinct sectors.

### Transport--Non-Invariance Identity

The support graph has the following exact operator interpretation.

**Theorem 2.2 (Transport--Non-Invariance Identity).** \label{prop:paper3-transport-noninvariance}
For a unitary $U$ and an orthogonal projector $Q_j$ in a complete sectorization,

$$
\sum_{i\ne j}\lVert Q_iUQ_j\rVert_F^2
=\lVert(I-Q_j)UQ_j\rVert_F^2
=\frac12\lVert[U,Q_j]\rVert_F^2.
$$

**Proof.** Orthogonality gives $I-Q_j=\sum_{i\ne j}Q_i$, so the first equality is the Pythagorean decomposition of the outgoing block. Put $Q=Q_j$. Relative to $V=\operatorname{im}Q\oplus\ker Q$, the commutator has off-diagonal blocks $(I-Q)UQ$ and $-QU(I-Q)$. Unitarity gives $\lVert(I-Q)UQ\rVert_F^2=\operatorname{tr}(Q)-\lVert QUQ\rVert_F^2$ and $\lVert QU(I-Q)\rVert_F^2=\operatorname{tr}(Q)-\lVert QU^\dagger Q\rVert_F^2$. The two compressed operators are adjoints, so
$\lVert QUQ\rVert_F=\lVert QU^\dagger Q\rVert_F$. Hence the two off-diagonal blocks have equal Frobenius mass, and their squared norms sum to $\lVert[U,Q]\rVert_F^2$. $\square$

This is Proposition 3.3 of Paper II \cite{paper2}; the proof is included to
fix notation and make the composition argument self-contained.

**Corollary 2.3 (Sector invariance).** For unitary $U$, vertex $j$ has no
outgoing off-diagonal edge if and only if $[U,Q_j]=0$.

This result is local to one generator. It does not assert that paths in the resulting support graph compose nontrivially.

***

## Projected Matrix Composition

### Composition Operator

**Definition 3.1 (Two-step composition operator).** \label{def:paper3-composition-operator}
For sectors $j,k,i$ and generators $g_1,g_2\in S$, define

$$
C_{ikj}(g_2,g_1)
=Q_i\rho(g_2)Q_k\rho(g_1)Q_j.
$$

The ordered triple $(j,k,i)$ is **composition-active** if this operator is nonzero for at least one ordered pair $(g_1,g_2)$.

**Definition 3.2 (Two-step composition graph).**
The graph $\mathcal G^{(2)}_{\mathrm{comp}}$ contains $j\Rightarrow i$ when there are $k\in\mathcal I$ and $g_1,g_2\in S$ such that $C_{ikj}(g_2,g_1)\ne0$.

The graph square $\mathcal G_S^2$ contains $j\leadsto i$ when there is an intermediate $k$ with edges $j\to k$ and $k\to i$. The two relations are deliberately different.

### Composition-to-Path Inclusion

**Theorem 3.3 (Composition-to-Path Inclusion).** \label{prop:paper3-composition-implies-path}
If $C_{ikj}(g_2,g_1)\ne0$, then

$$
Q_k\rho(g_1)Q_j\ne0
\quad\text{and}\quad
Q_i\rho(g_2)Q_k\ne0.
$$

Consequently,

$$
\mathcal G^{(2)}_{\mathrm{comp}}\subseteq\mathcal G_S^2.
$$

**Proof.** A product with a zero factor is zero. $\square$

The converse can fail because nonzero factors can have a zero product.

**Definition 3.4 (Witness-level obstruction set).** \label{def:paper3-witness-obstruction-set}
The witnessed obstruction set is

$$
\mathcal O^{(2)}_{\mathrm{wit}}
=\left\{(j,k,i,g_2,g_1):
Q_k\rho(g_1)Q_j\ne0,
\ Q_i\rho(g_2)Q_k\ne0,
\ C_{ikj}(g_2,g_1)=0
\right\}.
$$

**Definition 3.5 (Path-level obstruction set).** \label{def:paper3-path-obstruction-set}
The graph-only path obstruction set is

$$
\mathcal O^{(2)}_{\mathrm{path}}
=\left\{(j,k,i):
j\to k\to i\text{ in }\mathcal G_S,
\ C_{ikj}(g_2,g_1)=0\ \forall g_1,g_2\in S
\right\}.
$$

The Image--Kernel Criterion acts on a fixed witness tuple in
$\mathcal O^{(2)}_{\mathrm{wit}}$. The canonical five-pair census is a
path-level statement in $\mathcal O^{(2)}_{\mathrm{path}}$.

***

## Exact Obstruction Theorems

### Image--Kernel Criterion

**Theorem 4.1 (Image--Kernel Criterion).** \label{thm:paper3-image-kernel}
Fix $i,k,j$ and $g_1,g_2$. Set

$$
A=Q_i\rho(g_2)Q_k,
\qquad
B=Q_k\rho(g_1)Q_j.
$$

Then

$$
C_{ikj}(g_2,g_1)=AB=0
\quad\Longleftrightarrow\quad
\operatorname{im}B\subseteq\ker A.
$$

In particular, $A\ne0$ and $B\ne0$ do not imply $AB\ne0$.

**Proof.** The product $AB$ vanishes exactly when $A(Bv)=0$ for every $v$, which is equivalent to every vector in $\operatorname{im}B$ belonging to $\ker A$. $\square$

This theorem identifies the information discarded by the support graph. A tuple
belongs to $\mathcal O^{(2)}_{\mathrm{wit}}$ exactly when both factors are
nonzero and the displayed image--kernel inclusion holds. An edge records only
that a block is nonzero; it does not record its image subspace or the kernel of
the next block.

### Composition Mass and Efficiency

For a fixed path and generator pair, define

$$
M_{ikj}(g_2,g_1)=\lVert C_{ikj}(g_2,g_1)\rVert_F
$$

and, when both factors are nonzero,

$$
\eta_{ikj}(g_2,g_1)
=\frac{\lVert AB\rVert_F}
{\lVert A\rVert_F\lVert B\rVert_F}.
$$

Submultiplicativity gives $0\le\eta\le1$. While the support graph records only
that the denominator is nonzero, the quantity $\eta$ measures the extent to
which the two incident blocks are compositionally aligned.

### Disjoint Endpoint Block-Support Obstruction

Suppose now that

$$
V=\bigoplus_{b\in\mathcal B}V_b,
\qquad
I=\sum_b\Pi_b,
$$

and that both the action and sectorization respect this decomposition:

$$
[\rho(g),\Pi_b]=0,
\qquad
[Q_i,\Pi_b]=0
$$

for every $g,i,b$. Write

$$
Q_i=\bigoplus_bQ_i^{(b)},
\qquad
\operatorname{BlockSupp}(Q_i)
=\{b:Q_i^{(b)}\ne0\}.
$$

**Theorem 4.2 (Disjoint Endpoint Block-Support Obstruction).** \label{thm:paper3-block-composition}
If

$$
\operatorname{BlockSupp}(Q_i)
\cap
\operatorname{BlockSupp}(Q_j)
=\varnothing,
$$

then, for every $L\ge1$, every choice of intermediate sectors, and every
sequence $g_1,\ldots,g_L$ of group elements,

$$
Q_i\rho(g_L)Q_{k_{L-1}}\cdots
Q_{k_1}\rho(g_1)Q_j=0.
$$

**Proof.** Every factor is block diagonal, so the full product is block diagonal. Its restriction to block $b$ contains $Q_i^{(b)}$ on the left and $Q_j^{(b)}$ on the right. For every $b$, at least one of these endpoint restrictions is zero. Hence every block of the product vanishes. $\square$

**Corollary 4.3 (Hybrid sectors do not switch blocks).**
Under the same block-preservation hypotheses, for $b\ne c$,

$$
\Pi_b Q_i\rho(g_2)Q_k\rho(g_1)Q_j\Pi_c=0.
$$

A hybrid intermediate sector can therefore be incident to edges carried by
different physical-block components without transferring amplitude between
them. This follows by commuting the physical-block projectors through the
factors and using $\Pi_b\Pi_c=0$.

**Corollary 4.4 (All-length obstruction).**
Under the hypotheses of Theorem~\ref{thm:paper3-block-composition}, graph paths of arbitrary length between disjoint-block endpoints remain operator-inactive after inserting the corresponding sector projectors.

### Local Promotion Criteria

The obstruction theorem gives an exact criterion and two convenient sufficient
certificates.

**Proposition 4.5 (Exact local promotion criterion).**
For $A=Q_i\rho(g_2)Q_k$ and $B=Q_k\rho(g_1)Q_j$,

$$
AB\ne0
\quad\Longleftrightarrow\quad
\exists v\in\operatorname{im}B\text{ such that }Av\ne0.
$$

Two useful sufficient certificates are:

1. $B\ne0$ and $A$ is injective on $\operatorname{im}B$;
2. $\operatorname{im}B=\operatorname{im}Q_k$ and $A\ne0$.

**Proof.** The equivalence is the negation of Theorem~\ref{thm:paper3-image-kernel}.
For (1), any nonzero vector in $\operatorname{im}B$ survives $A$. For (2),
$A=AQ_k$ is nonzero on some vector of
$\operatorname{im}Q_k=\operatorname{im}B$. $\square$

***

## The Canonical Rubik Realization

### Declared System

The canonical realization uses

$$
V=V_{\mathrm{cp}}\oplus V_{\mathrm{ep}}
\oplus V_{\mathrm{co}}\oplus V_{\mathrm{eo}},
$$

with dimensions $64+144+8+12=228$. The nine QH projectors
$Q_1,\ldots,Q_9$ are the joint spectral projectors of the commuting
quarter-turn and half-turn averages of Papers I and II \cite{paper1,paper2}.
They form a complete orthogonal family. Every face-turn matrix and each
projector preserves the four physical blocks, so the hypotheses of
Theorem~\ref{thm:paper3-block-composition} hold.

The direct graph uses the 18 standard face turns, with each nonzero block
decided by the exact integer and $\mathbb Z[\sqrt{-3}]$ construction of
Paper II \cite{paper2}. Among the 36 unordered pairs of sectors, its
off-diagonal edges are exactly
$$
S_2\text{--}S_5,\ S_2\text{--}S_6,\ S_3\text{--}S_6,\ S_3\text{--}S_7,\ S_4\text{--}S_6,
\ S_4\text{--}S_9,\ S_5\text{--}S_6,\ S_6\text{--}S_7,\ S_7\text{--}S_9,\ S_8\text{--}S_9.
$$
The exact physical-block supports are

| Sector | $\operatorname{BlockSupp}(Q_i)$ |
|---|---|
| $S_1$ | cp, ep |
| $S_2$ | eo |
| $S_3$ | ep, eo |
| $S_4$ | ep, co |
| $S_5$ | eo |
| $S_6$ | ep, eo |
| $S_7$ | cp, ep, co, eo |
| $S_8$ | cp |
| $S_9$ | cp, co |


### Five Distance-Two Endpoint Pairs and Six Routes

There are five unordered endpoint pairs with disjoint physical-block support at shortest support-graph distance two. They give six unoriented two-step routes, because the pair $S_6$--$S_9$ has two intermediate sectors:

| Endpoints | Endpoint block support | Intermediate sector(s) |
|---|---|---:|
| S2--S4 | eo vs. ep+co | S6 |
| S3--S9 | ep+eo vs. cp+co | S7 |
| S4--S5 | ep+co vs. eo | S6 |
| S4--S8 | ep+co vs. cp | S9 |
| S6--S9 | ep+eo vs. cp+co | S4, S7 |

Comparing the physical-block supports gives thirteen disjoint-support pairs.
Their complete shortest-distance census is:

| Shortest support-graph distance | Unordered block-disjoint endpoint pairs |
|---:|---|
| 2 | $S_2$--$S_4$, $S_3$--$S_9$, $S_4$--$S_5$, $S_4$--$S_8$, $S_6$--$S_9$ |
| 3 | $S_2$--$S_9$, $S_3$--$S_8$, $S_5$--$S_9$, $S_6$--$S_8$ |
| 4 | $S_2$--$S_8$, $S_5$--$S_8$ |
| Disconnected | $S_1$--$S_2$, $S_1$--$S_5$ |

The distances can be checked directly from the ten-edge list. The successive
neighbor layers about $S_9$ are
$\{S_4,S_7,S_8\}$, $\{S_3,S_6\}$, and $\{S_2,S_5\}$; those about
$S_8$ are $\{S_9\}$, $\{S_4,S_7\}$, $\{S_3,S_6\}$, and
$\{S_2,S_5\}$. These layers determine all listed distances except
$S_2$--$S_4$ and $S_4$--$S_5$, which are nonadjacent and share neighbor
$S_6$. Sector $S_1$ has no off-diagonal neighbor, accounting for the two
disconnected pairs. Thus $13=5+4+2+2$.

In the nontrivial component on $S_2,\ldots,S_9$,
there are $\binom82=28$ unordered endpoint pairs, of which 11 have disjoint
physical-block support and are graph-reachable. Each of these 11 pairs has
exact all-length projected-composition vanishing by the block-support theorem.
The fraction $11/28$ counts reachable pairs in this component that are
identified as obstructions by disjoint endpoint support. Overlapping-support
pairs may have other image--kernel obstructions, so $11/28$ is not a fraction
of all composition obstructions.

The five endpoint pairs give six unoriented distance-two routes, or 12
directed triples. The statement below covers both routes from $S_6$ to $S_9$.

### Exact Vanishing and Numerical Comparison

**Proposition 5.1 (Distance-two obstruction witnesses).** \label{prop:paper3-canonical-five}
In the exact 228-dimensional realization, for each of the five canonical pairs, with endpoint projectors $Q_i$ and $Q_j$:

1. the endpoint block supports are disjoint, and the direct endpoint block vanishes: $Q_i\rho(g)Q_j=0$ for every generator $g$;
2. both adjacent edges of the listed two-step path are nonzero for some generators;
3. for every intermediate sector $k$ and all $18^2$ ordered generator pairs, $Q_i\rho(g_2)Q_k\rho(g_1)Q_j=0$;
4. for every finite length $L\ge1$, every sequence of face turns, and every choice of intermediate sectors, the routed projected composition $Q_i\rho(g_L)Q_{k_{L-1}}\cdots Q_{k_1}\rho(g_1)Q_j$ vanishes exactly.

The same holds with the two endpoints exchanged.

**Proof.** The physical-support table gives disjoint endpoint supports for
each pair. Theorem~\ref{thm:paper3-block-composition} then gives statements
(1), (3), and (4), in both orientations and for every choice of intermediate
sectors. Statement (2) follows from the exact ten-edge list: every adjacent
pair in each of the six listed routes is a direct edge. $\square$

For comparison, the retained complex128 calculation evaluates five of these
routes. Exhaustive evaluation over the $18^2$ ordered generator pairs gives:

| Endpoints | Intermediate | Max left edge | Max right edge | Max product ($S^2$) |
|---|---:|---:|---:|---:|
| S2--S4 | S6 | 0.577350 | 3.464102 | $1.098\times10^{-16}$ |
| S3--S9 | S7 | 3.605551 | 4.062019 | $3.017\times10^{-15}$ |
| S4--S5 | S6 | 3.464102 | 0.816497 | $1.553\times10^{-16}$ |
| S4--S8 | S9 | 1.000000 | 2.828427 | $1.060\times10^{-15}$ |
| S6--S9 | S7 | 3.605551 | 4.062019 | $2.937\times10^{-15}$ |

The left and right columns are independently maximized over $g_2\in S$ and
$g_1\in S$. They summarize the individual edge strengths and need not arise
from the same ordered generator pair. The final column is the maximum over all
$(g_2,g_1)\in S^2$. The edge maxima are order one, while the composition
maxima are at floating-point roundoff scale. Theorem~\ref{thm:paper3-block-composition} explains
the pattern structurally: the two incident edges use different physical-block
components of the intermediate sector.

![Image--kernel obstruction and numerical comparison for five routes. Factor norms are maximized separately; each product maximum ranges over all $18^2$ ordered generator pairs. The exact zeros follow from Proposition 5.1, independently of the numerical tolerance.](../../figures/paper3/fig1_composition_obstruction.png)

***

## Support Graphs as Overapproximations

Keeping the block maps $T_{ij}(g)$ is sufficient to decide composition,
whereas their Boolean support or scalar maxima $K^S_{ij}$ discard the
witness-specific subspace geometry. A reduced description can retain the
actual incoming image and outgoing kernel. Singular values alone, without
the associated directions, do not determine their relative position.

The mass tensor $M$ and efficiency $\eta$ quantify individual routes once
the maps are available. For longer routes, the propagated-image recursion
in Appendix B replaces independent tests of the isolated factors.

***

## Related Work

The support graph is a Boolean abstraction of a family of linear maps. Boolean
zero-pattern calculus and combinatorial matrix theory record possible product
support, but they do not retain cancellation, image, kernel, or singular-direction
data \cite{brualdiRyser1991,hornJohnson2013}. The inclusion
$\mathcal G^{(2)}_{\mathrm{comp}}\subseteq\mathcal G_S^2$ is the corresponding
one-sided abstraction statement for projected sector blocks.

Products selected from a declared family also occur in switched linear systems
\cite{liberzon2003}. Here the question is when a Boolean path in a sector
support graph is realized by a nonzero ordered product. The image--kernel
criterion supplies the exact local obstruction, and
the block-support theorem supplies an all-length structural obstruction.

Linear representations of free monoids and noncommutative rational series
provide a direct comparison for word-indexed matrix products
\cite{berstelReutenauer2011}. In this context, the additional sector projectors select a
fixed route and can annihilate an otherwise admissible product. The resulting
image--kernel condition is also the local matrix incidence underlying the
rank-stratified treatment in \cite{paper7}; that broader incidence geometry is
not needed for the criterion proved here.

The underlying image, kernel, singular-value, and block-matrix language is
standard matrix analysis \cite{hornJohnson2013}. The ambient finite-group
language is standard representation theory \cite{serre1977,curtisReiner1962}.

***

## Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite)
provides the companion
under `experiments/paper3/`: Lean sources,
theorem-to-source correspondence in `FORMALIZATION_MAP.v3.md`, and
reproduction instructions in the package README. The retained numerical
control reconstructs the nine projectors and evaluates all $18^2$ ordered
products for the five plotted routes. These floating-point comparisons
supplement the exact block-support argument. The companion records the
scope and verification status of the formalization separately from the
reader PDF.

***

## Conclusion

Boolean support preserves direct incidence but discards the subspace
geometry needed for composition. The image--kernel criterion identifies the
missing local datum, while physical-block preservation makes the obstruction
persistent at every finite length. The Rubik census exhibits that persistence
at three distinct shortest graph distances: reachability through hybrid
sectors does not make their independent block components communicate.

***

## Appendix A: Reduced Matrices and Numerical Comparison

Let $B_i$ be an orthonormal basis matrix for $Q_iV$, so $Q_i=B_iB_i^\dagger$. Then

$$
Q_i\rho(g_2)Q_k\rho(g_1)Q_j
=B_i\left(B_i^\dagger\rho(g_2)B_k\right)
\left(B_k^\dagger\rho(g_1)B_j\right)B_j^\dagger.
$$

Because left multiplication by $B_i$ and right multiplication by
$B_j^\dagger$ preserve nonzero status and Frobenius norm,

$$
\left\lVert Q_i\rho(g_2)Q_k\rho(g_1)Q_j\right\rVert_F
=
\left\lVert
\left(B_i^\dagger\rho(g_2)B_k\right)
\left(B_k^\dagger\rho(g_1)B_j\right)
\right\rVert_F.
$$

Thus the numerical comparison can use the reduced matrices without repeated
dense $228\times228$ products.

The root-of-unity realization used for the retained comparison has the
following maximum Frobenius residuals:

| Check | Maximum residual |
|---|---:|
| Pairwise commutators of $A_{18},\mathrm{QT}_{\mathrm{all}},\mathrm{HT}_{\mathrm{all}}$ | $3.77\times10^{-16}$ |
| Projector idempotence | $4.19\times10^{-15}$ |
| Projector Hermiticity | $8.03\times10^{-17}$ |
| Pairwise projector orthogonality | $3.21\times10^{-15}$ |
| Completeness $\lVert\sum_iQ_i-I\rVert_F$ | $1.32\times10^{-14}$ |
| Joint invariance under the three QH operators | $3.58\times10^{-14}$ |
| Cross-physical-block projector mass | $1.44\times10^{-15}$ |

Iterative joint diagonalization returns nine sectors with sorted dimensions

$$
[1,2,8,20,26,27,39,39,66]
$$

at clustering tolerances $10^{-6},10^{-8},10^{-10},10^{-12}$.
The direct-edge threshold in this
comparison is $5\times10^{-2}$, and the registration and composition-zero
tolerance is $10^{-10}$. These numerical controls are separate from the
exact nonzero relation and vanishing proofs.

***

## Appendix B: Longer Paths

For a path $i_0\to i_1\to\cdots\to i_n$, define recursively

$$
W_0=Q_{i_0}V,
\qquad
W_r=Q_{i_r}\rho(g_r)W_{r-1}.
$$

The projected composition is nonzero exactly when $W_n\ne\{0\}$. A Boolean support path verifies only that each isolated block map is nonzero on some input; it does not verify that the propagated subspace $W_{r-1}$ avoids the next kernel. This recursion is the natural higher-length replacement for graph powers.

Under the hypotheses of Theorem~\ref{thm:paper3-block-composition}, every $W_r$ remains inside the physical blocks present at the source. Therefore no sequence of block-respecting projectors and group elements can connect disjoint-block endpoints.
