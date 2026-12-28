# All-Depth Carrier Accessibility for Routed Composition

### Factorization, Survivor Recursion, and Image--Kernel Obstructions

**WuJun Chen**

Independent Researcher

*RIME Paper XX, version 2.0. Carrier-resolved routed composition, survivor
recursion, and exact Rubik endpoint activity.*

***

## Abstract

Boolean support paths need not yield nonzero routed operator products. For transports and sector idempotents preserving a finite direct-sum carrier decomposition, we factor every routed product carrierwise. Disjoint endpoint carrier support forces vanishing at every finite depth; on a shared carrier, image--kernel containment and a survivor recursion give exact route-level tests.

For the canonical 228-dimensional Rubik realization with the original face-turn transports, the 81 ordered sector pairs split as $81=9+20+14+38$, with minimum active depths $0,1,2,\infty$. The active distance-two class contains 14 of the 24 graph-distance-two pairs; the other 10 vanish by carrier separation. A sector-return span criterion makes activity upward closed in depth. Half-turn return identities therefore give the complete profile $|\mathcal R_d|=9,29,43$ for $d=0$, $d=1$, and $d\ge2$, respectively.

**Keywords:** carrier decomposition; routed operator products; support graphs; image--kernel containment; survivor recursion; endpoint activity.

---

## Notation {.unnumbered}

| Symbol | Meaning |
|---|---|
| $K$, $V$ | coefficient field and finite-dimensional vector space |
| $B$, $V_b$, $\Pi_b$ | carrier labels, carrier summands, and carrier projections |
| $I$, $Q_i$ | sector labels and complete sector idempotents |
| $G$, $R_g$ | declared transport labels and carrier-preserving maps |
| $\operatorname{Supp}_B(i)$ | carrier support of sector $i$ |
| $T_{i\leftarrow j}(\mathbf g;\mathbf k)$ | one labelled routed operator product |
| $\mathcal C_d(i,j)$ | span of depth-$d$ routed products with endpoints $(j,i)$ |
| $\mathcal P_d^{(b)}$, $\mathcal P_d$, $\mathcal R_d$ | carrier paths, aggregate support paths, and active routed pairs |
| $A_r$, $B_r$ | suffix and prefix at an internal route cut |
| $W_r^{(b)}$ | carrier-local propagated survivor subspace at step $r$ |
| $D_{\mathrm{act}}(i,j)$ | minimum positive active depth, or $\infty$ |
| $\widehat D_{\mathrm{act}}(i,j)$ | minimum active depth including depth zero, or $\infty$ |
| $D_2$, $D_2^{\mathrm{act}}$ | ordered graph-distance-two pairs, and the active subclass with shared carrier support |

---

## 1. Problem and Main Results

### 1.1 The Support--Composition Gap

A path in a graph of nonzero one-step blocks need not correspond to a nonzero product of the associated operators. Consecutive factors can act on different invariant carriers, or a routed prefix can land in the kernel of the remaining suffix. The question studied here is the all-depth form of that gap for a declared finite carrier decomposition:

> **When does a support path witness a nonzero routed product, and when does carrier separation or image--kernel containment force vanishing?**

The central result is an exact carrierwise factorization of every routed product. Operator activity then lies inside carrier-resolved support paths, which in turn lie inside the aggregate support graph. Disjoint endpoint carrier support forces vanishing at every finite depth. Overlap leaves a carrier-local image--kernel or survivor test.

**Table 1.1: Support admission, carrier factorization, and the Rubik endpoint census.**

| Observable | Status | Exact statement |
|---|---|---|
| Aggregate support path | Necessary admission | $\mathcal R_d\subseteq\mathcal P_d$ |
| Carrier-resolved path | Intermediate layer | $\mathcal R_d\subseteq\bigcup_b\mathcal P_d^{(b)}\subseteq\mathcal P_d$ |
| Disjoint endpoint carriers | All-depth vanishing | $\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)=\varnothing\Rightarrow\mathcal C_d(i,j)=\{0\}$ |
| Shared carrier support | Exact local test | image--kernel containment or survivor recursion |
| Rubik ordered pairs | Finite endpoint census | $81=9+20+14+38$; depths $0,1,2,\infty$; $|\mathcal R_d|=9,29,43$ |

### 1.2 Related work

Paper I v3.0 \cite{paper1} constructs the exact 228-dimensional canonical Rubik representation and its spectral certificates. Paper II v3.0 \cite{paper2} certifies the nine joint-spectral projections and the exact ten-edge direct-support graph. Paper III v3.0 \cite{paper3} proves the all-length disjoint-support obstruction and develops image--kernel tests. These supply the Rubik inputs below. Paper VII v3.0 \cite{paper7} studies related carrier-resolved incidence and rank protection for anti-Hermitian generators, rather than the original transports used here.

Matrix support patterns and their graph interpretations belong to combinatorial matrix theory and algebraic graph theory \cite{brualdiRyser1991,godsilRoyle2001}. Invariant direct sums and blockwise operator products are standard linear algebra \cite{hornJohnson2013}. The present contribution is the typed, depth-indexed organization of these facts for routed products, including the distinction between aggregate support, carrier-resolved paths, and operator activity.

Finite Markov-chain aggregation asks when a state partition yields an exact reduced chain \cite{kemenySnell1976,buchholz1994}. Paper XIX v1.0 \cite{paper19} aggregates Rubik Frobenius transport weights into a scalar Markov chain and measures the failure of coarse dynamics to intertwine with fine dynamics by a Gram defect. The two papers record different losses: XIX shows that exact aggregate mass and energy need not give dynamic closure, while XX shows that exact one-step support need not give a nonzero matrix-valued composition.

### 1.3 Organization

Sections 2--3 define the carrier data, routed products, and sector-return criterion. Sections 4--5 prove carrier factorization and the image--kernel and survivor tests. Section 6 gives sharpness examples. Section 7 determines the Rubik endpoint classes and depth profiles, and compares them with scalar Markov activity. Appendix A lists the exact distance-two witnesses.

---

## 2. Carrier Data

Let $V$ be a finite-dimensional vector space over a field $K$. Fix a finite carrier index set $B$ and a direct-sum decomposition

$$
V=\bigoplus_{b\in B}V_b.
$$

Write $\Pi_b:V\to V_b\hookrightarrow V$ for the associated projection. Thus

$$
\Pi_b\Pi_c=\delta_{bc}\Pi_b,
\qquad
\sum_{b\in B}\Pi_b=I_V.
$$

Let $G$ be a set of declared transport labels. For each $g\in G$, let $R_g\in\operatorname{End}_K(V)$ satisfy

$$
[R_g,\Pi_b]=0 \quad\text{for every }b\in B.
$$

Let $I$ be a finite sector index set. A sectorization is a family of idempotents $Q_i\in\operatorname{End}_K(V)$ satisfying

$$
Q_i\ne0,
\qquad
Q_iQ_j=0\ (i\ne j),
\qquad \sum_{i\in I}Q_i=I_V,
$$

and the carrier-preservation condition

$$
[Q_i,\Pi_b]=0 \quad\text{for every }i\in I,\ b\in B.
$$

The nonzero hypothesis is used below: it makes every diagonal pair active at depth zero.

Orthogonality or self-adjointness of the $Q_i$ is not required. If the data are Hilbert-space projections, the same argument applies with orthogonal direct sums.

Define the carrier component of an operator by

$$
R_g^{(b)}=\left.\Pi_bR_g\Pi_b\right|_{V_b}\in\operatorname{End}_K(V_b),
\qquad
Q_i^{(b)}=\Pi_bQ_i\Pi_b\big|_{V_b}\in\operatorname{End}_K(V_b).
$$

The carrier support of sector $i$ is

$$
\operatorname{Supp}_B(i)
 :=\{b\in B:Q_i^{(b)}\ne0\}.
$$

This is an operator support label: it records the carriers on which $Q_i$ acts nontrivially.

We identify

$$
\bigoplus_{b\in B}\operatorname{End}_K(V_b)
$$

with the corresponding block-diagonal subalgebra of $\operatorname{End}_K(V)$.

---

## 3. Routed Products and Depth Spaces

For depth $d\ge 1$, choose transport labels

$$
(g_1,\ldots,g_d)\in G^d
$$

and intermediate sectors $(k_1,\ldots,k_{d-1})\in I^{d-1}$. For endpoints $j,i\in I$, set

$$
i_0=j,\qquad i_r=k_r\ (1\le r<d),\qquad i_d=i,
$$

and define the routed product

$$
T_{i\leftarrow j}(\mathbf g;\mathbf k)
 =Q_{i_d}R_{g_d}Q_{i_{d-1}}R_{g_{d-1}}\cdots
   Q_{i_1}R_{g_1}Q_{i_0}.
$$

For $d=1$, the middle string is empty. For $d=0$, define

$$
T_{i\leftarrow j}(\varnothing)=Q_iQ_j.
$$

The depth-$d$ routed composition space is the finite-dimensional subspace

$$
\mathcal C_d(i,j)
 =\operatorname{span}_K\{T_{i\leftarrow j}(\mathbf g;\mathbf k)\}.
$$

Define the direct support relation by

$$
j\longrightarrow i
\quad\Longleftrightarrow\quad
Q_iR_gQ_j\ne0\text{ for some }g\in G.
$$

Let $\mathcal P_d$ be the ordered endpoint relation defined by length-$d$ paths in this support graph. Let $\mathcal R_d$ be the routed-composition relation

$$
(j,i)\in\mathcal R_d
\quad\Longleftrightarrow\quad
\mathcal C_d(i,j)\ne\{0\}.
$$

**Proposition 3.1 (Support Overapproximation).** For every $d\ge1$,

$$
\mathcal R_d\subseteq\mathcal P_d.
$$

**Proof.** If one routed product is nonzero, none of its adjacent projected factors

$$
Q_{k_r}R_{g_r}Q_{k_{r-1}}
$$

can be zero. Each factor therefore supplies the corresponding edge of a length-$d$ support path. $\square$

**Theorem 3.2 (Sector-Return Span Criterion).** Fix a target sector $i$. Suppose there exist coefficients $a_g$, of finite support if $G$ is infinite, and a scalar $c_i\ne0$ such that

$$
\sum_{g\in G}a_g\,Q_i R_g Q_i
=c_i Q_i.
$$

Then every nonzero routed product ending at $i$ extends by one further declared transport. More strongly, the depth spaces are nested:

$$
\mathcal C_d(i,j)
\subseteq
\mathcal C_{d+1}(i,j)
$$

for every source $j$ and every depth $d\ge0$.

**Proof.** Let $T$ be a depth-$d$ routed product ending at $i$. Then $Q_i T=T$. The return identity rearranges to

$$
T
=\frac1{c_i}\sum_{g\in G}a_g\,Q_i R_g Q_i T.
$$

Each summand $Q_i R_g Q_i T$ is a depth-$(d+1)$ routed product with the same endpoints, obtained by inserting a return step at the target. Hence $T$ lies in $\mathcal C_{d+1}(i,j)$, and the same holds for every linear combination of such products. If some depth-$d$ product is nonzero, at least one extended product is nonzero, because a vanishing extension of every return would force $c_i T=0$. $\square$

The criterion uses the original transport operators $R_g$. It does not apply to a transformed generating set whose return blocks vanish.

For each carrier $b$, define the carrier-restricted direct support relation by

$$
j\longrightarrow_b i
\quad\Longleftrightarrow\quad
Q_i^{(b)}R_g^{(b)}Q_j^{(b)}\ne0
\text{ for some }g\in G,
$$

and let $\mathcal P_d^{(b)}$ be its length-$d$ path relation. The carrier factorization below gives the sharper three-level containment

$$
\mathcal R_d\subseteq\bigcup_{b\in B}\mathcal P_d^{(b)}
\subseteq\mathcal P_d.
$$

The first inclusion is an all-depth operator statement; the second forgets the carrier label. A path in $\mathcal P_d$ can therefore be stitched from edges on different carriers and fail to represent one block-diagonal routed product. Theorem 4.1 gives a structural sufficient condition for strictness: a support path whose endpoints have disjoint carrier support belongs to $\mathcal P_d\setminus\mathcal R_d$.

---

## 4. All-Depth Carrier Factorization

**Theorem 4.1 (All-Depth Carrier Factorization).** Under the carrier data above, every depth-$d$ routed product for $d\ge1$ has the blockwise decomposition

$$
T_{i\leftarrow j}(\mathbf g;\mathbf k)
=\bigoplus_{b\in B}
T^{(b)}_{i\leftarrow j}(\mathbf g;\mathbf k),
$$

where

$$
T^{(b)}_{i\leftarrow j}(\mathbf g;\mathbf k)
=Q_i^{(b)}R_{g_d}^{(b)}Q_{k_{d-1}}^{(b)}\cdots
Q_{k_1}^{(b)}R_{g_1}^{(b)}Q_j^{(b)}
\in\operatorname{End}_K(V_b).
$$

Consequently,

$$
\mathcal C_d(i,j)
\subseteq
\bigoplus_{b\in
\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)}
\operatorname{End}_K(V_b).
$$

In particular, if

$$
\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)=\varnothing,
$$

then

$$
T_{i\leftarrow j}(\mathbf g;\mathbf k)=0
\quad\text{for every finite depth }d\ge0,
$$

and hence $\mathcal C_d(i,j)=\{0\}$ for every $d$.

**Proof.** The commutation hypotheses imply that every transport and every sector projector is block diagonal for the direct sum $V=\bigoplus_bV_b$:

$$
R_g=\bigoplus_{b\in B}R_g^{(b)},
\qquad
Q_\ell=\bigoplus_{b\in B}Q_\ell^{(b)}.
$$

Products of block-diagonal operators are block diagonal, and multiplication of direct sums is componentwise. Substituting these decompositions into the definition of $T_{i\leftarrow j}$ gives

$$
T_{i\leftarrow j}
 =\bigoplus_{b\in B}
 \left(Q_i^{(b)}R_{g_d}^{(b)}Q_{k_{d-1}}^{(b)}\cdots
 Q_{k_1}^{(b)}R_{g_1}^{(b)}Q_j^{(b)}\right),
$$

which is the asserted factorization.

The same blockwise calculation proves the sharper inclusion above: if a routed product is nonzero, at least one carrier component is nonzero, and that component supplies a path in $\mathcal P_d^{(b)}$.

If $b\notin\operatorname{Supp}_B(i)$, then $Q_i^{(b)}=0$; if $b\notin\operatorname{Supp}_B(j)$, then $Q_j^{(b)}=0$. Therefore a component can be nonzero only when $b$ lies in the intersection of the endpoint supports. This proves the containment and, when the intersection is empty, the all-depth zero conclusion. The depth-zero case is the same calculation with $T_{i\leftarrow j}=Q_iQ_j$. $\square$

**Corollary 4.2 (Strict Support--Composition Separation).** If a length-$d$ support path joins endpoints $j,i$ with $\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)=\varnothing$, then

$$
(j,i)\in\mathcal P_d\setminus\mathcal R_d.
$$

**Proof.** The path gives membership in $\mathcal P_d$. Theorem 4.1 makes every routed product with those endpoints zero, so the pair is absent from $\mathcal R_d$. $\square$

### 4.1 Rank and image consequences

**Corollary 4.3 (Carrierwise Image Bound).** For every routed product,

$$
\operatorname{im}T_{i\leftarrow j}
\subseteq
\bigoplus_{b\in\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)}V_b.
$$

**Corollary 4.4 (Rank Additivity).** Over the declared field $K$,

$$
\operatorname{rank}T_{i\leftarrow j}
=\sum_{b\in B}\operatorname{rank}
T^{(b)}_{i\leftarrow j}.
$$

**Proof.** The image of a block-diagonal map is the direct sum of the images of its carrier components. Dimensions of finite direct sums add, giving both claims. $\square$

For the depth spaces, define the carrier projection

$$
\operatorname{pr}_b:\mathcal C_d(i,j)\to\operatorname{End}_K(V_b)
$$

by taking the $b$-th block. Theorem 4.1 implies

$$
\mathcal C_d(i,j)\subseteq
\bigoplus_{b\in\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)}
\operatorname{pr}_b(\mathcal C_d(i,j)).
$$

The block resolution of each operator is exact. The displayed inclusion does not assert that every combination of carrierwise components is realized by one common route.

### 4.2 Carrier profiles and minimum active depth

The **carrier profile** of sector $i$ is the finite rank vector

$$
\mathbf p_i
=\left(\operatorname{rank}Q_i^{(b)}\right)_{b\in B}.
$$

Its nonzero coordinates recover $\operatorname{Supp}_B(i)$. This vector distinguishes pure sectors, supported on one carrier, from hybrid sectors, supported on more than one carrier.

Define the minimum positive active depth

$$
D_{\mathrm{act}}(i,j)
=\inf\{d\ge1:\mathcal C_d(i,j)\ne\{0\}\},
$$

with value $\infty$ when no positive active depth exists. Depth zero is excluded from this quantity. For endpoint classification that includes the identity-sector case, define

$$
\widehat D_{\mathrm{act}}(i,j)
=\inf\{d\ge0:\mathcal C_d(i,j)\ne\{0\}\},
$$

with the same convention at $\infty$. Since $\mathcal C_0(i,j)=\operatorname{span}\{Q_iQ_j\}$ and the sector projectors are nonzero and pairwise orthogonal, $\widehat D_{\mathrm{act}}(i,j)=0$ exactly when $i=j$; otherwise it equals $D_{\mathrm{act}}(i,j)$.

**Corollary 4.5 (Carrier and Graph Lower Gates).** If $D_{\mathrm{act}}(i,j)<\infty$, then

$$
\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)\ne\varnothing
$$

and

$$
\operatorname{dist}_{\mathcal G}(j,i)
\le D_{\mathrm{act}}(i,j).
$$

**Proof.** The first condition is the contrapositive of Theorem 4.1. The second follows from Proposition 3.1 at the first active depth. $\square$

Neither gate is sufficient: shared carrier support can still fail the image--kernel criterion, and a shortest graph path can be operator-inactive.

---

## 5. Image--Kernel Criterion and Survivor Recursion

Every internal cut of a route supplies an exact obstruction criterion. For a depth-$d$ route and $1\le r<d$, write

$$
B_r
=Q_{i_r}R_{g_r}Q_{i_{r-1}}\cdots Q_{i_1}R_{g_1}Q_{i_0}
$$

for the routed prefix, and write

$$
A_r
=Q_{i_d}R_{g_d}Q_{i_{d-1}}\cdots R_{g_{r+1}}Q_{i_r}
$$

for the routed suffix. Then the full routed product is $A_rB_r$. Under the carrier hypotheses, both factors preserve every $V_b$; define their carrier blocks by

$$
A_r^{(b)}:=A_r\big|_{V_b}\in\operatorname{End}_K(V_b),
\qquad
B_r^{(b)}:=B_r\big|_{V_b}\in\operatorname{End}_K(V_b).
$$

**Theorem 5.1 (Arbitrary-Depth Image--Kernel Criterion).** At every internal cut $r$,

$$
T_{i\leftarrow j}(\mathbf g;\mathbf k)=0
\quad\Longleftrightarrow\quad
\operatorname{im}B_r\subseteq\ker A_r.
$$

Under the carrier hypotheses of Theorem 4.1, this is equivalent to

$$
\operatorname{im}B_r^{(b)}\subseteq\ker A_r^{(b)}
\quad\text{for every }b\in B.
$$

**Proof.** For arbitrary linear maps $A_r$ and $B_r$, the product $A_rB_r$ is zero exactly when $A_r$ annihilates every vector in the image of $B_r$. This proves the first equivalence. Theorem 4.1 makes both prefix and suffix block diagonal, so $A_rB_r=\bigoplus_b A_r^{(b)}B_r^{(b)}$. A direct-sum operator is zero exactly when every component is zero; applying the first equivalence on each $V_b$ gives the carrierwise statement. $\square$

### 5.1 Carrierwise survivor recursion

For every carrier $b$, define

$$
W_0^{(b)}=\operatorname{im}Q_j^{(b)},
\qquad
W_r^{(b)}=Q_{i_r}^{(b)}R_{g_r}^{(b)}W_{r-1}^{(b)}
\quad(1\le r\le d).
$$

**Theorem 5.2 (Carrierwise Survivor Recursion and Promotion).** For every declared route,

$$
\operatorname{im}T_{i\leftarrow j}(\mathbf g;\mathbf k)
=\bigoplus_{b\in B}W_d^{(b)}.
$$

Consequently,

$$
T_{i\leftarrow j}(\mathbf g;\mathbf k)\ne0
\quad\Longleftrightarrow\quad
W_d^{(b)}\ne\{0\}\text{ for at least one }b\in B.
$$

**Proof.** The restriction of the routed product to $V_b$ is the carrier-local product from Theorem 4.1. Its image is obtained by starting with $\operatorname{im}Q_j^{(b)}$ and applying the carrier-local factors in route order, which is precisely the recursion defining $W_d^{(b)}$. The full product is the direct sum of these restrictions, so its image is the direct sum of their images. A finite direct sum is nonzero exactly when at least one summand is nonzero. $\square$

At each step this gives the exact local survival gate

$$
W_r^{(b)}\ne\{0\}
\quad\Longleftrightarrow\quad
W_{r-1}^{(b)}\not\subseteq
\ker\!\left(Q_{i_r}^{(b)}R_{g_r}^{(b)}\right).
$$

An intermediate sector may have incident edges on different carriers, but the block-diagonal factors never mix them. Aggregate graph paths can therefore exist even when every carrier-local route vanishes.

![Endpoint carrier support supplies an exact all-depth obstruction only in the disjoint case. Carrier overlap does not establish a nonzero composition.](../../figures/paper20/fig1_carrier_survivor_gate.png)

---

## 6. Sharpness and Finite Examples

Shared carrier support permits both activity and vanishing. With one carrier $B=\{b\}$, one sector $Q_i=I$, and $R_g=I$, every depth product is $I$.

Shared carrier support is likewise insufficient for nonzero composition. Take $V_b=K^2$, let $Q_j$ project onto the first coordinate, and let the leftmost factor in a route project onto the second coordinate. The endpoint supports both equal $\{b\}$, but the routed product is zero by image--kernel containment.

**Proposition 6.1 (Exact Four-Dimensional $Z_2$ Witness).** There is a four-dimensional representation of $Z_2$ and a three-sector decomposition for which $\mathcal R_2\subsetneq\mathcal P_2$, while the missing endpoint pair is inactive at every finite depth.

**Proof.** Let $V=A\oplus B$ with ordered basis $(a_0,a_1,b_0,b_1)$ and let the nonidentity element $s\in Z_2$ act by

$$
R_s(a_0)=a_1,\quad R_s(a_1)=a_0,
\qquad
R_s(b_0)=b_1,\quad R_s(b_1)=b_0.
$$

Let $Q_0,Q_1,Q_2$ be the coordinate projectors onto the sectors

$$
\operatorname{im}Q_0=\operatorname{span}\{a_0\},\qquad
\operatorname{im}Q_1=\operatorname{span}\{a_1,b_0\},\qquad
\operatorname{im}Q_2=\operatorname{span}\{b_1\}.
$$

Then

$$
Q_1R_sQ_0\ne0,
\qquad
Q_2R_sQ_1\ne0,
$$

so the support graph contains $0\to1\to2$. However,

$$
Q_2R_sQ_1R_sQ_0=0.
$$

The first step lands in $Ka_1\subset A$, and every later factor preserves $A\oplus B$, while $Q_2$ is supported only on $B$. More strongly, Theorem 4.1 gives $\mathcal C_d(2,0)=\{0\}$ for every $d$. $\square$

### 6.1 Exact shared-carrier obstruction census

A second four-dimensional control uses one carrier $V_b=K^4$, three coordinate sectors of dimensions $(1,2,1)$, and two permutation transports

$$
g=(0\ 1),\qquad h=(2\ 3).
$$

Every nonzero sector has the same carrier support $\{b\}$. Nevertheless,

$$
Q_1R_gQ_0\ne0,
\qquad
Q_2R_hQ_1\ne0,
\qquad
Q_2R_hQ_1R_gQ_0=0.
$$

The incoming image is $Ke_1$, whereas the outgoing factor is supported on the $e_2$ direction inside the same intermediate sector. This is strict within-carrier image--kernel containment.

The exact census enumerates all $3^3\cdot2^2=108$ depth-two labelled routes in this model. It finds 24 routes with two nonzero adjacent factors, of which 16 have nonzero products and eight are strict shared-carrier obstructions. Every matrix entry and rank is evaluated over the integers.

---

## 7. Exact Rubik Endpoint Activity

Let $Q_1,\ldots,Q_9$ be the canonical joint-spectral projectors of the 228-dimensional Rubik representation, and let $\rho(g)$ range over its 18 face-turn generators. Paper II v3.0 proves that $Q_1$ is invariant under every $\rho(g)$ and that all off-diagonal projected blocks meeting $S_1$ vanish. Although 12 non-diagonal ordered pairs involving $S_1$ have overlapping physical-block support, these identities force factor-zero obstruction and all-depth vanishing.

**Theorem 7.1 (Exact Rubik $S_1$-Isolation).** In the exact 228-dimensional Rubik realization:

1. *Bidirectional off-diagonal vanishing.* For every $t \ne S_1$ and every face-turn generator $g$,
   $Q_t\rho(g)Q_{S_1}=0$ and $Q_{S_1}\rho(g)Q_t=0$.
2. *Depth-two factor-zero obstruction.* For every $t \ne S_1$, every intermediate sector $k$, and every ordered generator pair $(g_1,g_2)$, at least one of
   $Q_k\rho(g_1)Q_{S_1}$ or $Q_t\rho(g_2)Q_k$
   vanishes identically, and symmetrically at least one of
   $Q_k\rho(g_1)Q_t$ or $Q_{S_1}\rho(g_2)Q_k$
   vanishes identically. Hence
   $$
   Q_t\rho(g_2)Q_k\rho(g_1)Q_{S_1}=0,
   \qquad
   Q_{S_1}\rho(g_2)Q_k\rho(g_1)Q_t=0.
   $$
3. *All-finite-depth vanishing.* At depth zero, $Q_tQ_{S_1}=Q_{S_1}Q_t=0$ for $t\ne S_1$. At every positive depth $d$, for every such $t$ and every route with intermediate sectors $(k_1,\dots,k_{d-1})$ and generators $(g_1,\dots,g_d)$,
   $$
   T_{t\leftarrow S_1}(\mathbf g;\mathbf k)=0
   \qquad\text{and}\qquad
   T_{S_1\leftarrow t}(\mathbf g;\mathbf k)=0.
   $$
   Moreover, for every $d \ge 1$, every such route $(s_0,\dots,s_d)$ with $s_0=S_1$, $s_d\ne S_1$ (or $s_0\ne S_1$, $s_d=S_1$) contains at least one step $r \in \{0,\dots,d-1\}$ whose individual projected factor $Q_{s_{r+1}}\rho(g_{r+1})Q_{s_r}$ is identically zero.

**Proof.** Paper II v3.0 \cite{paper2} proves $Q_t\rho(g)Q_{S_1}=0$ for all $t\ne S_1$ and all $g$, and $Q_{S_1}\rho(g)=\rho(g)Q_{S_1}$. Combining this commutation with mutual orthogonality $Q_{S_1}Q_t=0$ ($t\ne S_1$) yields $Q_{S_1}\rho(g)Q_t = \rho(g)Q_{S_1}Q_t = 0$, proving (1).

For (2), fix $t\ne S_1$, $k$, and $(g_1,g_2)$. If $k=S_1$, then $Q_t\rho(g_2)Q_k=Q_t\rho(g_2)Q_{S_1}=0$; if $k\ne S_1$, then $Q_k\rho(g_1)Q_{S_1}=0$. Using idempotence $Q_k^2=Q_k$,
$Q_t\rho(g_2)Q_k\rho(g_1)Q_{S_1}=(Q_t\rho(g_2)Q_k)(Q_k\rho(g_1)Q_{S_1})=0$.
The incoming direction into $S_1$ is symmetric.

For (3), the depth-zero case is orthogonality. At positive depth, write the product as $Q_t M Q_{S_1}$ or $Q_{S_1}M Q_t$, where the middle product $M$ commutes with $Q_{S_1}$. The first expression equals $Q_tQ_{S_1}M=0$ and the second equals $M Q_{S_1}Q_t=0$. Along any sector sequence crossing between $S_1$ and the other sectors, at least one adjacent pair crosses this boundary. The corresponding one-step projected factor is zero by (1). $\square$

**Proposition 7.2 (Exact Rubik Pair Partition).** There are exactly 12 non-diagonal ordered pairs with overlapping physical-block support and an $S_1$ endpoint. These are precisely the overlapping pairs in different connected components of the exact direct-support graph, namely $\{S_1\}$ and $\{S_2,\ldots,S_9\}$.

The 81 ordered Rubik sector pairs partition into three exact, disjoint classes:

- **26** ordered pairs (13 unordered) with disjoint physical-block support, all vanishing at every finite depth by the all-length disjoint-support theorem of Paper III;
- **12** ordered pairs with overlapping physical-block support and an $S_1$ endpoint, all vanishing at every finite depth by Theorem 7.1; and
- **43** ordered pairs with overlapping physical-block support, consisting of nine diagonal pairs (including $(S_1,S_1)$), 20 orientations of the ten direct edges, and 14 ordered pairs at graph distance two that share carrier support.

Thus the 38 pairs in the first two classes vanish at every finite depth.

**Proof.** The physical-block support table of Paper III gives 26 disjoint-support pairs and 12 non-diagonal overlapping pairs incident to $S_1$. Paper II's direct graph has components $\{S_1\}$ and $\{S_2,\ldots,S_9\}$, so the latter 12 are exactly the overlapping pairs separated by these components. Among the remaining pairs, the support table and graph give nine diagonal pairs, 20 directed edges, and 14 overlapping distance-two pairs. These counts sum to 81. Theorem 4.1 and Theorem 7.1 give all-depth vanishing for the first two classes. $\square$

**Corollary 7.3 (Exact Finite Endpoint-Activity Census).** Exactly 43 of the 81 ordered sector pairs admit a nonzero finite routed product. Their endpoint depths $\widehat D_{\mathrm{act}}$ are 0 for the nine diagonal pairs, 1 for the 20 oriented direct-support edges, and 2 for the 14 ordered pairs in $D_2^{\mathrm{act}}$. The other 38 pairs have zero routed products at every finite depth, so $\widehat D_{\mathrm{act}}=\infty$.

**Proof.** Each sector projector is nonzero, giving the nine depth-zero cases. The exact Paper II direct-support graph identifies the 20 oriented edges with one-step nonzero projected blocks. For each of the 14 ordered pairs in $D_2^{\mathrm{act}}$, an exact two-step product is nonzero; one such witness for each pair is listed in Appendix A. Graph distance two excludes a one-step product, so these minimum depths are exact. Proposition 7.2 gives all-depth vanishing for the remaining 38 pairs. $\square$

Equivalently, let $\Delta_9=\{(i,i):1\le i\le9\}$, let $\vec E$ be the ordered edge relation of the exact direct-support graph, let $D_2$ be its ordered distance-two relation, let

$$
D_2^{\mathrm{act}}
=
\bigl\{
(i,j):
d_G(i,j)=2
\text{ and }
\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)\ne\varnothing
\bigr\},
$$

and let $Z$ be the all-depth zero class. The ordinary distance-two relation has $|D_2|=24$. The complementary 10 ordered pairs are both orientations of Paper III's five canonical obstruction pairs, which have graph distance two and disjoint physical-block support. These classes are disjoint and exhaust all ordered endpoint pairs:

$$
\{\widehat D_{\mathrm{act}}=0\}=\Delta_9,\qquad
\{\widehat D_{\mathrm{act}}=1\}=\vec E,\qquad
\{\widehat D_{\mathrm{act}}=2\}=D_2^{\mathrm{act}},\qquad
\{\widehat D_{\mathrm{act}}=\infty\}=Z,
$$

with $|\Delta_9|=9$, $|\vec E|=20$, $|D_2^{\mathrm{act}}|=14$, and $|Z|=38$. The two zero mechanisms are distinct: the 12 overlapping $S_1$ pairs have a zero adjacent factor, whereas Paper III's five distance-two obstruction pairs vanish by carrier separation despite their support paths.

### 7.1 Half-turn returns and complete depth profiles

Let $S_H$ be the six half-turn generators and let

$$
H=\frac16\sum_{h\in S_H}\rho(h)
$$

be their average. Paper II v3.0 proves $HQ_i=\eta_i Q_i$, with half-turn eigenvalues

$$
\eta
=\Bigl(1,1,\tfrac23,1,1,\tfrac23,\tfrac13,1,\tfrac13\Bigr).
$$

In particular $\eta_i>0$ for every sector. Therefore

$$
\sum_{h\in S_H}Q_i\rho(h)Q_i
=6\eta_i Q_i,
$$

Every sector therefore satisfies Theorem 3.2. These are the original transports $\rho(g)$; Paper VII's anti-Hermitian half-turn generators are zero.

**Theorem 7.4 (Exact Rubik Depth Profiles).** For the canonical Rubik realization and every ordered pair $(j,i)$,

$$
\mathcal C_d(i,j)\ne\{0\}
\quad\Longleftrightarrow\quad
d\ge\widehat D_{\mathrm{act}}(i,j),
$$

with the convention that the inequality fails when $\widehat D_{\mathrm{act}}(i,j)=\infty$. Consequently the 81 ordered pairs have the following active depths:

| Endpoint class | Count | Active depths |
|---|---:|---|
| Diagonal pairs | 9 | $0,1,2,\ldots$ |
| Direct-support pairs | 20 | $1,2,3,\ldots$ |
| Active distance-two pairs | 14 | $2,3,4,\ldots$ |
| All-depth zero pairs | 38 | none |

and

$$
|\mathcal R_d|
=
\begin{cases}
9,& d=0,\\
29,& d=1,\\
43,& d\ge2.
\end{cases}
$$

**Proof.** Corollary 7.3 supplies the minimum depths. Theorem 3.2 and the half-turn return identity extend every nonzero routed product by one further half-turn return at the target, so activity is upward closed. The complementary pairs vanish at every finite depth by Proposition 7.2. The displayed counts follow by adding the classes whose minimum depth is at most $d$. $\square$

Paper XIX v1.0 records a scalar Markov chain on the same exact transport graph, with positive diagonal retention. Write $N_d^{\mathrm{sc}}$ for the number of ordered sector pairs whose $d$-step scalar mass is positive. The exact XIX transition matrix gives

$$
N_d^{\mathrm{sc}}
=
\begin{cases}
9,& d=0,\\
29,& d=1,\\
53,& d=2,\\
61,& d=3,\\
65,& d\ge4.
\end{cases}
$$

The matrix-valued relation $\mathcal R_d$ has the same counts at depths $0$ and $1$, then saturates at $43$. Scalar retention and mass transport therefore continue to enlarge the reachable relation after matrix-valued activity has stopped. The two saturated counts differ by

$$
\boxed{65-43=22.}
$$

These 22 ordered pairs lie in the nontrivial component $\{S_2,\ldots,S_9\}$. They are Boolean-reachable in the scalar chain, but every matrix-valued route between them is strictly zero. They comprise 11 unordered endpoint pairs.

![Scalar Markov activity and matrix-valued routing activity on the canonical Rubik sectors. Both relations have 9 pairs at depth 0 and 29 pairs at depth 1. The scalar chain continues to 53, 61, and 65, while matrix-valued activity saturates at 43. The saturated difference is 22 ordered pairs.](../../figures/paper20/fig2_scalar_matrix_activity.png)

---

## 8. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite) provides the Lean companion, finite controls, and reproduction instructions under `experiments/paper20/`. The statement-to-source map is `FORMALIZATION_MAP.v2.md`. The formalization covers the sector-return criterion and exact Rubik endpoint and depth-profile results, using fixed Paper I--III inputs. The general carrier factorization, image--kernel criterion, and survivor recursion are proved above; the retained floating-point censuses provide bounded numerical checks only.

---

## 9. Conclusion

Carrierwise factorization separates graph reachability from operator activity, while image--kernel containment and survivor propagation decide individual routes. Sector returns turn minimum active depths into complete depth profiles. In the canonical Rubik realization, these ingredients classify all 81 ordered endpoint pairs and explain the 22-pair gap between saturated scalar reachability and matrix-valued activity.

## Appendix A: Exact Two-Step Witnesses

**Table A.1: Exact two-step witnesses for the 14 ordered pairs in $D_2^{\mathrm{act}}$.**

Table A.1 records one exact witness for each ordered pair in $D_2^{\mathrm{act}}$. The Mid column gives the intermediate sector. The 18 generators are indexed from zero in lexicographic order: axis in $\{0,1,2\}$, side in $\{-1,1\}$, and direction in $\{-1,1,2\}$. The listed pair is $(g_1,g_2)$, so the witnessed product is

$$
Q_{\mathrm{target}}\,\rho(g_2)\,Q_{\mathrm{mid}}\,\rho(g_1)\,Q_{\mathrm{source}}\ne0.
$$

| Source | Mid | Target | $(g_1,g_2)$ |
|---|---:|---|---:|
| $S_3$ | $S_6$ | $S_2$ | $(7,0)$ |
| $S_7$ | $S_6$ | $S_2$ | $(12,0)$ |
| $S_2$ | $S_6$ | $S_3$ | $(12,0)$ |
| $S_4$ | $S_6$ | $S_3$ | $(6,0)$ |
| $S_5$ | $S_6$ | $S_3$ | $(12,0)$ |
| $S_3$ | $S_6$ | $S_4$ | $(7,0)$ |
| $S_7$ | $S_6$ | $S_4$ | $(12,0)$ |
| $S_3$ | $S_6$ | $S_5$ | $(7,0)$ |
| $S_7$ | $S_6$ | $S_5$ | $(12,0)$ |
| $S_2$ | $S_6$ | $S_7$ | $(6,0)$ |
| $S_4$ | $S_6$ | $S_7$ | $(6,0)$ |
| $S_5$ | $S_6$ | $S_7$ | $(6,0)$ |
| $S_8$ | $S_9$ | $S_7$ | $(12,0)$ |
| $S_7$ | $S_9$ | $S_8$ | $(6,0)$ |

These are existence witnesses, not a classification of which generator pairs are active for each endpoint pair.
