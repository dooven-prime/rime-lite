# Incidence Geometry of Projected Operator Composition

### Rank Protection, Carrier Incidence, and the Exact $2/9$ Law

**WuJun Chen**

Independent Researcher

*RIME Paper VII, version 3.0. Rank protection, carrier-resolved incidence,
and exact fixed-frame Rubik routing.*

***

## Abstract

Projected factors have nonzero product precisely when the image of the right
factor is not contained in the kernel of the left factor. For two nonzero
factors, full intermediate rank of either protects their product. Rank
stratification gives dimension and codimension formulae in free and common-carrier matrix-pair
spaces, distinct from the pullback geometry of a represented family.

In the canonical 228-dimensional Rubik realization, the nine-sector frame and
the anti-Hermitian generators $X_g=(\rho(g)-\rho(g)^\ast)/2$ classify the
two-step routes. Every quarter-turn pair has the same 18 supported sector
triples and the same 4 zero triples, so

$$
\boxed{
N_{\mathrm{zero}}:N_{\mathrm{supported}}=2:9.
}
$$

The same ratio holds for every generator subset containing at least one
quarter turn, and for sector-independent nonnegative real generator-pair
weights with positive total quarter-turn mass.

**Keywords:** image--kernel incidence; rank protection; carrier
decomposition; routed operator products; Rubik representation.

***

## 1. Introduction

### 1.1 The routed-product question

The local question is elementary:

> Why can $A\ne0$ and $B\ne0$ coexist with $AB=0$?

The answer is exact:

$$
\operatorname{im}B\subseteq\ker A.
$$

This condition is invisible to Boolean factor support. It depends on the
relative position of two subspaces in the intermediate vector space. For
projected operator blocks, it is therefore the first geometric datum that must
be checked after a support path has been found.

The paper treats three layers of this static problem. Rank protection
excludes a nonzero zero-product when either factor has full intermediate
rank. A declared common carrier decomposition replaces free incidence by a
product of carrierwise loci. In the canonical Rubik frame, every
quarter-turn pair then has the same supported and zero triple counts.

### 1.2 Related work

The matrix inequalities and singular-value bounds are standard
\cite{hornJohnson2013}. Determinantal and incidence strata are standard
objects in algebraic geometry \cite{harris1992,fulton1998,eisenbud1995}. The
carrier-structured locus is a direct product of these standard incidence
strata; the dimension formulas follow by blockwise addition. The distinction
between Boolean zero patterns and evaluated matrix products is adjacent to
qualitative matrix theory and structural controllability
\cite{brualdiRyser1991,lin1974structural}. Routed products may also be viewed
through path and quiver evaluation \cite{schiffler2014}.

Paper I v3.0 \cite{paper1}, Paper II v3.0 \cite{paper2}, and Paper III v3.0
\cite{paper3} supply the published Rubik spectral and support inputs.
Paper III's block-local obstruction covers all
finite projected compositions under its physical-block hypotheses; the
carrier-disjoint clause of Theorem 6.2 is its one-product specialization.
The present paper treats static depth-two incidence.

### 1.3 Organization

Sections 3--6 develop incidence geometry and rank protection. Section 7
proves the exact Rubik classification and its weighted extension. Section 8
separates routed products from full words and commutators, and ambient
incidence from represented pullbacks.

***

## 2. Notation

Let $V$ be a finite-dimensional complex Hilbert space with a complete
orthogonal sectorization

$$
V=\bigoplus_{i\in\mathcal I}E_i,
\qquad
I=\sum_{i\in\mathcal I}Q_i,
\qquad
Q_iQ_j=\delta_{ij}Q_i.
$$

Let $\mathcal Y=\{Y_a\}_{a\in\mathcal A}$ be a declared finite operator
family. The family need not lie in a commutant.

When a common carrier structure is invoked, it is separately declared as

$$
V=\bigoplus_{\beta\in\mathcal B}H_\beta,
\qquad
I=\sum_{\beta\in\mathcal B}C_\beta,
$$

with orthogonal carrier projectors $C_\beta$. The structured results require

$$
[Q_i,C_\beta]=0,
\qquad
[Y_a,C_\beta]=0
$$

for every $i,a,\beta$. These hypotheses are additional to sectorization.
They give carrier-resolved sector spaces

$$
E_{i,\beta}=Q_iC_\beta V,
\qquad
E_i=\bigoplus_\beta E_{i,\beta}.
$$

For a sector triple $(i,k,j)$ and ordered operator pair $(a,b)$, define

$$
A_{ik}^a
=Q_iY_aQ_k:E_k\to E_i,
\qquad
B_{kj}^b
=Q_kY_bQ_j:E_j\to E_k.
$$

Write

$$
d_i=\dim E_i,\qquad d_k=\dim E_k,\qquad d_j=\dim E_j.
$$

The routed projected composition is

$$
T_{ikj}^{a,b}
=
Q_iY_aQ_kY_bQ_j
=
A_{ik}^aB_{kj}^b.
$$

The arrow convention is $j\longrightarrow k\longrightarrow i$.

A support path records only

$$
A_{ik}^a\ne0,\qquad B_{kj}^b\ne0.
$$

The routed product $T_{ikj}^{a,b}$ may still vanish.

The full two-letter word block is a different object:

$$
W_{ij}^{a,b}
=Q_iY_aY_bQ_j
=\sum_{k\in\mathcal I}T_{ikj}^{a,b}.
$$

If the declared family is a skew-Hermitian Lie family
$\mathcal X=\{X_g\}$, then the projected commutator is

$$
C_{ij}^{g,h}
=Q_i[X_g,X_h]Q_j
=W_{ij}^{g,h}-W_{ij}^{h,g}.
$$

The routed term, the full word, and the commutator are distinct objects.

***

## 3. Image--Kernel Incidence

### Theorem 3.1 (Image--Kernel Criterion)

Let

$$
A:\mathbb C^n\to\mathbb C^m,
\qquad
B:\mathbb C^p\to\mathbb C^n.
$$

Then

$$
AB=0
\quad\Longleftrightarrow\quad
\operatorname{im}B\subseteq\ker A.
$$

**Proof.** If $AB=0$, then $A(Bv)=0$ for every $v\in\mathbb C^p$, so every
vector in $\operatorname{im}B$ lies in $\ker A$. Conversely, if
$\operatorname{im}B\subseteq\ker A$, then $A(Bv)=0$ for every $v$, hence
$AB=0$. $\square$

### Closed and constructible loci

Define

$$
Z_{m,n,p}
=
\{(A,B)\in
\operatorname{Mat}_{m\times n}(\mathbb C)
\times
\operatorname{Mat}_{n\times p}(\mathbb C):AB=0\}.
$$

The entries of $AB$ are polynomial in the entries of $A$ and $B$, so
$Z_{m,n,p}$ is a closed affine algebraic set.

The nonzero-factor incidence locus is

$$
Z_{m,n,p}^{\times}
=
Z_{m,n,p}\cap\{A\ne0\}\cap\{B\ne0\}.
$$

It is constructible, not generally a closed subvariety. Fixed exact-rank
pieces are locally closed strata.

### Proposition 3.2 (Ambient Generic Nonincidence)

Assume $m,n,p\ge1$. The complement of $Z_{m,n,p}$ is a nonempty Zariski-open
dense subset of the free matrix-pair space. Consequently, $Z_{m,n,p}$ and
$Z_{m,n,p}^{\times}$ have Lebesgue measure zero.

**Proof.** The zero-product equations are polynomial, and they do not vanish
identically on the ambient matrix-pair space. Thus their common zero set is a
proper closed algebraic subset. Its complement is nonempty, Zariski open, and
dense; every proper complex algebraic subset has real Lebesgue measure zero.
$\square$

This proposition concerns freely varying matrix pairs. A constrained
parameter family may still meet $Z_{m,n,p}$.

***

## 4. Rank-Stratified Geometry

### Theorem 4.1 (Fixed-A-Rank Incidence Stratum)

For $0\le r\le\min(m,n)$, let

$$
I_r
=
\{(A,B):\operatorname{rank}A=r,\ AB=0\}.
$$

Then $I_r$ is locally closed and

$$
\dim I_r
=
r(m+n-r)+p(n-r).
$$

Its codimension in
$\operatorname{Mat}_{m\times n}\times\operatorname{Mat}_{n\times p}$ is

$$
\operatorname{codim}I_r
=
(m-r)(n-r)+pr.
$$

**Proof.** The rank-$r$ matrices $A$ form a locally closed stratum of
dimension $r(m+n-r)$. For fixed $A$, the condition $AB=0$ requires every
column of $B$ to lie in the $(n-r)$-dimensional space $\ker A$. The fiber has
dimension $p(n-r)$. As $A$ varies, its kernels form a rank-$(n-r)$ vector
bundle over the rank-$r$ stratum; the allowed matrices $B$ form its $p$-fold
direct sum. Adding base and fiber dimensions gives the first formula.
Subtracting from the ambient dimension $mn+np$ gives the codimension formula.
$\square$

For the nonzero-factor locus, the admissible $A$-ranks are exactly

$$
1\le r\le\min(m,n-1).
$$

The upper bound is $r<n$, not $r<\min(m,n)$. In particular, if $m<n$, a
full-row-rank matrix with $r=m$ still has a nontrivial kernel and can
participate in a nonzero zero-product.

### Theorem 4.2 (Fixed Double-Rank Incidence Stratum)

Let

$$
I_{r,s}
=
\{(A,B):
\operatorname{rank}A=r,\qquad
\operatorname{rank}B=s,\qquad
AB=0\}.
$$

This stratum is nonempty exactly when

$$
0\le r\le\min(m,n),
\qquad
0\le s\le\min(n-r,p).
$$

When nonempty,

$$
\dim I_{r,s}
=
r(m+n-r)+s(n-r+p-s).
$$

**Proof.** Choose a rank-$r$ matrix $A$, contributing
$r(m+n-r)$ dimensions. Its kernel has dimension $n-r$. A rank-$s$ map
$B:\mathbb C^p\to\ker A$ exists exactly when
$s\le\min(n-r,p)$ and belongs to a rank-$s$ matrix stratum of dimension
$s(n-r+p-s)$. $\square$

### Corollary 4.3 (Relative Codimension by Rank Product)

Assume $0\le r\le\min(m,n)$ and $0\le s\le\min(n-r,p)$, so the incidence
stratum is nonempty. Inside the ambient rank-pair stratum

$$
\{(A,B):\operatorname{rank}A=r,\ \operatorname{rank}B=s\},
$$

the incidence condition $AB=0$ has relative codimension

$$
rs.
$$

**Proof.** The ambient rank-pair stratum has dimension

$$
r(m+n-r)+s(n+p-s).
$$

Subtracting the dimension in Theorem 4.2 gives $rs$. $\square$

This formula isolates the alignment cost after the two ranks have already
been fixed. Rank deficiency and image--kernel alignment are distinct
conditions.

### Corollary 4.4 (Square-Block Asymptotics)

For $d\ge2$, $m=n=p=d$, and $1\le r\le d-1$,

$$
\begin{aligned}
\operatorname{codim}I_r&=(d-r)^2+dr=d^2-dr+r^2,\\
\min_{1\le t\le d-1}\operatorname{codim}I_t
&=\left\lceil\frac{3d^2}{4}\right\rceil.
\end{aligned}
$$

The minimum is attained at the integer or integers nearest $d/2$.

Thus the dominant nonzero-factor incidence stratum has codimension
asymptotic to $3d^2/4$ in the $2d^2$-dimensional free matrix-pair space.

![Exact fixed-rank codimension values for square blocks. The blue bars show the minimum of $\operatorname{codim}I_r=(d-r)^2+dr$ over admissible nonzero ranks, against the $2d^2$ ambient dimension and the $3d^2/4$ asymptotic.](../../figures/paper7/fig1_incidence_codimension.png)

***

## 5. Rank Protection

Return to a sector triple:

$$
A:E_k\to E_i,
\qquad
B:E_j\to E_k,
\qquad
d_k=\dim E_k.
$$

Define

$$
L=[\operatorname{rank}A=d_k],
\qquad
R=[\operatorname{rank}B=d_k].
$$

The condition $L$ means that $A$ has full column rank, which is possible only
when $d_i\ge d_k$. Similarly, the condition $R$ means that $B$ has full row
rank, which is possible only when $d_j\ge d_k$.

### Theorem 5.1 (Rank-Protected Product Survival)

Let $A\ne0$ and $B\ne0$.

1. If $\operatorname{rank}A=d_k$, then $AB\ne0$.
2. If $\operatorname{rank}B=d_k$, then $AB\ne0$.

More quantitatively,

$$
\|AB\|_F
\ge
\sigma_{\min}(A)\|B\|_F
$$

when $A$ has full column rank, and

$$
\|AB\|_F
\ge
\sigma_{\min}(B)\|A\|_F
$$

when $B$ has full row rank.

**Proof.** Full column rank gives $\ker A=0$, so Theorem 3.1 rules out
$AB=0$ for nonzero $B$. Applying the smallest-singular-value inequality to
each column of $B$ gives the first norm bound. For the dual statement, use
$(AB)^\ast=B^\ast A^\ast$ and note that $B^\ast$ has full column rank with
the same positive singular values as $B$. $\square$

The condition

$$
\operatorname{rank}A=\min(d_i,d_k)
$$

is not sufficient for left protection. If $d_i<d_k$, such a matrix has
maximum possible rank but still has a nonzero kernel. The same distinction
holds for $B$ when $d_j<d_k$.

The five rank-protection classes are:

| Class | Condition |
|-------|-----------|
| both-protected | $L\wedge R$ |
| left-only | $L\wedge\neg R$ |
| right-only | $\neg L\wedge R$ |
| unprotected-nonzero | $\neg L\wedge\neg R\wedge AB\ne0$ |
| unprotected-zero | $\neg L\wedge\neg R\wedge AB=0$ |

Absence of protection is necessary for incidence. An unprotected pair may
still have nonzero product.

***

## 6. Carrier-Structured Incidence

The free matrix-pair ambient treats every entry of $A$ and $B$ as an
independent coordinate. A represented system often supplies a smaller ambient
before any parameter pullback is considered. The first structured case is a
declared common block decomposition of the source, intermediate, and target
spaces.

### Definition 6.1 (Common-Carrier Matrix-Pair Ambient)

Let

$$
E_i=\bigoplus_{\beta\in\mathcal B}E_{i,\beta},
\qquad
E_k=\bigoplus_{\beta\in\mathcal B}E_{k,\beta},
\qquad
E_j=\bigoplus_{\beta\in\mathcal B}E_{j,\beta},
$$

where

$$
m_\beta=\dim E_{i,\beta},
\qquad
n_\beta=\dim E_{k,\beta},
\qquad
p_\beta=\dim E_{j,\beta}.
$$

The common-carrier matrix-pair ambient is

$$
\mathcal M_{\mathcal B}
=
\left(\bigoplus_\beta
\operatorname{Mat}_{m_\beta\times n_\beta}(\mathbb C)\right)
\times
\left(\bigoplus_\beta
\operatorname{Mat}_{n_\beta\times p_\beta}(\mathbb C)\right).
$$

Write $A=\bigoplus_\beta A_\beta$ and
$B=\bigoplus_\beta B_\beta$. Its structured zero-product locus is

$$
Z_{\mathcal B}
=\{(A,B)\in\mathcal M_{\mathcal B}:AB=0\}.
$$

Zero-dimensional carrier blocks are permitted and contribute no coordinates.

### Theorem 6.2 (Carrier Product Decomposition)

The structured zero-product locus decomposes as

$$
Z_{\mathcal B}
=
\prod_{\beta\in\mathcal B}Z_{m_\beta,n_\beta,p_\beta}.
$$

Equivalently,

$$
AB=0
\quad\Longleftrightarrow\quad
A_\beta B_\beta=0\ \text{for every }\beta
\quad\Longleftrightarrow\quad
\operatorname{im}B_\beta\subseteq\ker A_\beta
\ \text{for every }\beta.
$$

If the exact carrier supports

$$
\mathcal S(A)=\{\beta:A_\beta\ne0\},
\qquad
\mathcal S(B)=\{\beta:B_\beta\ne0\}
$$

are disjoint, then $AB=0$.

**Proof.** Common-carrier reduction gives
$AB=\bigoplus_\beta A_\beta B_\beta$. A direct-sum operator vanishes exactly
when every block vanishes. Apply Theorem 3.1 to each block. The final statement
follows because one factor of every carrier-local product is then zero.
$\square$

The disjoint-support clause is sufficient, not necessary. If the carrier
supports overlap, zero product is still possible through carrier-local
image--kernel alignment.

### Theorem 6.3 (Fixed Carrier-Rank Stratum)

Fix a carrier rank vector

$$
\mathbf r=(r_\beta)_\beta,
\qquad
0\le r_\beta\le\min(m_\beta,n_\beta).
$$

The locally closed stratum of $Z_{\mathcal B}$ with
$\operatorname{rank}A_\beta=r_\beta$ for every $\beta$ has dimension

$$
\dim I_{\mathbf r}^{\mathcal B}
=
\sum_\beta
\left[
r_\beta(m_\beta+n_\beta-r_\beta)
+p_\beta(n_\beta-r_\beta)
\right]
$$

and codimension in $\mathcal M_{\mathcal B}$

$$
\operatorname{codim}_{\mathcal M_{\mathcal B}}
I_{\mathbf r}^{\mathcal B}
=
\sum_\beta
\left[
(m_\beta-r_\beta)(n_\beta-r_\beta)
+p_\beta r_\beta
\right].
$$

**Proof.** By Theorem 6.2, the stratum is the product of the corresponding
fixed-$r_\beta$ strata. Apply Theorem 4.1 blockwise and add dimensions.
$\square$

### Theorem 6.4 (Fixed Double Carrier-Rank Stratum)

Fix also $\mathbf s=(s_\beta)_\beta$. The structured fixed-double-rank
incidence stratum is nonempty exactly when

$$
0\le s_\beta\le\min(n_\beta-r_\beta,p_\beta)
$$

for every $\beta$. When nonempty, it has dimension

$$
\dim I_{\mathbf r,\mathbf s}^{\mathcal B}
=
\sum_\beta
\left[
r_\beta(m_\beta+n_\beta-r_\beta)
+s_\beta(n_\beta-r_\beta+p_\beta-s_\beta)
\right].
$$

Inside the structured rank-$(\mathbf r,\mathbf s)$ matrix-pair stratum, its
relative codimension is

$$
\sum_\beta r_\beta s_\beta.
$$

**Proof.** Apply Theorem 4.2 and Corollary 4.3 independently on every carrier
block, then take the product. $\square$

### Corollary 6.5 (Diagonal Ambient and Pullback Boundary)

For the full diagonal pair ambient with $d$ scalar carrier blocks,

$$
A=\operatorname{diag}(a_1,\ldots,a_d),
\qquad
B=\operatorname{diag}(b_1,\ldots,b_d),
$$

one has

$$
AB=0
\quad\Longleftrightarrow\quad
a_\beta b_\beta=0
\ \text{for every }\beta.
$$

The zero-product locus is a union of coordinate linear spaces of dimension
$d$ in the $2d$-dimensional diagonal pair ambient. Its codimension is therefore
$d$, not one. Its nonzero-factor part is nonempty for $d\ge2$, for example by
choosing disjoint nonempty supports for $A$ and $B$.

By contrast, the represented map

$$
\Phi:\mathbb C^2\longrightarrow\mathcal M_{\mathcal B},
\qquad
\Phi(u,v)
=
\left(
\operatorname{diag}(u,0),
\operatorname{diag}(0,v)
\right)
$$

satisfies $AB=0$ identically. Hence
$\Phi^{-1}(Z_{\mathcal B})=\mathbb C^2$ has pullback codimension zero, while
both factors are nonzero on the open set $uv\ne0$.

The three ambient-relative quantities are

$$
\operatorname{codim}_{\text{free}}Z,
\qquad
\operatorname{codim}_{\text{structured}}Z_{\mathcal B},
\qquad
\operatorname{codim}_{\Theta}\Phi^{-1}(Z_{\mathcal B}).
$$

![Free matrix-pair incidence supplies a baseline, a declared common carrier decomposition replaces it by a product of blockwise incidence loci, and a represented parameter family may meet or lie inside that structured locus. Codimension is ambient-relative at every stage.](../../figures/paper7/fig3_structured_incidence_layers.png)

***

## 7. Exact Fixed-Frame Rubik Routing

The carrier theorems become represented statements only after a fixed sector
frame and labelled operator family are supplied. This section classifies the
two-step anti-Hermitian routes of the canonical nine-sector Rubik frame.
The nine sectors are labelled $S_1,\ldots,S_9$, as in Paper II
\cite{paper2}.

The represented family is the 18 labelled generators of the 228-dimensional
cubie representation. The routed operators are the anti-Hermitian parts

$$
X_g=\frac{\rho(g)-\rho(g)^\ast}{2}.
$$

For each order-two half turn, unitarity gives $\rho(g)^\ast=\rho(g)$, hence
$X_g=0$. The six half-turn generators therefore contribute no supported
route. Every supported off-diagonal route uses a quarter-turn pair.

### Proposition 7.1 (Transported-Frame Covariance)

Suppose a unitary $U$ transports two represented data sets by

$$
Q_i'=UQ_iU^{-1},
\qquad
C_\beta'=UC_\beta U^{-1},
\qquad
Y_{\alpha(a)}'=UY_aU^{-1},
$$

for explicit label bijections. Then corresponding routed products are
unitarily conjugate. Their Frobenius norms, carrier rank vectors, rank
protection classes, and vanishing or nonvanishing agree.

**Proof.** Substitute the transported projectors and operators into each
routed product. Adjacent $U^{-1}U$ factors cancel, leaving the unitary conjugate
of the original route. Unitary conjugation preserves ranks and Frobenius norms,
and the transported carrier projectors preserve the carrier labels up to the
declared bijection. $\square$

### Theorem 7.2 (Projection-Overlap Alignment Mass Law)

Let $\{P_i\}_{i\in\mathcal I}$ and $\{R_j\}_{j\in\mathcal J}$ be two complete
orthogonal projector families on the same finite-dimensional complex Hilbert
space $V$. Define the overlap mass table

$$
M_{ij}
=\operatorname{Re}\operatorname{tr}(P_i R_j)
=\|P_i R_j\|_F^2.
$$

Then:

1. $M_{ij}\ge 0$ for every $i,j$;
2. every row sum satisfies $\sum_{j\in\mathcal J} M_{ij}=\operatorname{Re}\operatorname{tr}(P_i)=\dim(\operatorname{im}P_i)$;
3. every column sum satisfies $\sum_{i\in\mathcal I} M_{ij}=\operatorname{Re}\operatorname{tr}(R_j)=\dim(\operatorname{im}R_j)$;
4. common unitary conjugation $(P_i,R_j)\mapsto(UP_iU^\ast,UR_jU^\ast)$ leaves
   every entry $M_{ij}$ unchanged.

**Proof.** Since $P_i^\ast=P_i=P_i^2$ and $R_j^\ast=R_j=R_j^2$, trace
cyclicity gives
$\operatorname{tr}((P_iR_j)^\ast(P_iR_j))=\operatorname{tr}(R_jP_iR_j)=\operatorname{tr}(P_iR_j)$,
which establishes $M_{ij}=\|P_iR_j\|_F^2\ge 0$. Summing over $j$ and using
$\sum_j R_j=I$ yields the row marginal; summing over $i$ yields the column
marginal. Unitary invariance follows directly from trace cyclicity. $\square$

### Theorem 7.3 (Refinement Aggregation and Converse Boundary)

Suppose each coarse projector decomposes as a finite orthogonal sum of refined
projectors:

$$
P_i=\sum_{\alpha}R_{i,\alpha},
\qquad
P_k=\sum_{\beta}R_{k,\beta},
\qquad
P_j=\sum_{\gamma}R_{j,\gamma}.
$$

Then for any operators $X,Y$,

$$
P_i X P_k Y P_j
=\sum_{\alpha,\beta,\gamma}
 R_{i,\alpha} X R_{k,\beta} Y R_{j,\gamma}.
$$

In particular, if every refined routed product vanishes, then the coarse routed
product vanishes. The converse is false in general: a zero coarse routed
product does not imply that each refined routed product vanishes.

**Proof.** Distributivity of matrix multiplication over finite sums gives the
triple-sum identity and the forward implication immediately. For the converse
boundary, take $V=\mathbb C^2$ with coarse projector $P=I_2=R_0+R_1$, where
$R_0=\operatorname{diag}(1,0)$ and $R_1=\operatorname{diag}(0,1)$, and set

$$
X=\begin{pmatrix}1&1\\0&0\end{pmatrix},
\qquad
Y=\begin{pmatrix}1&0\\-1&0\end{pmatrix}.
$$

Then $P X P Y P = XY = 0$, yet $R_0 X R_0 Y R_0 = \operatorname{diag}(1,0)\ne 0$
and $R_0 X R_1 Y R_0 = \operatorname{diag}(-1,0)\ne 0$; the two nonzero refined
routes cancel in the coarse sum. $\square$

### Theorem 7.4 (Exact Fixed-Frame Two-Ninths Law)

In the declared canonical nine-sector Rubik frame, a route
$(i,k,j,g,h)$ with $i\ne k$ and $k\ne j$ is supported when both factors
$Q_i X_g Q_k$ and $Q_k X_h Q_j$ are nonzero. Then:

1. the six half-turn generators vanish, so every supported route uses a
   quarter-turn pair;
2. every quarter-turn pair has the same 18 supported sector triples and the
   same 4 zero triples;
3. for any generator subset with $q$ quarter turns,

$$
N_{\mathrm{supported}}=18q^2,
\qquad
N_{\mathrm{zero}}=4q^2,
\qquad
N_{\mathrm{nonzero}}=14q^2;
$$

4. if $q>0$, then

$$
\boxed{
N_{\mathrm{zero}}:N_{\mathrm{supported}}=2:9.
}
$$

For the full 18-generator family this is $2{,}592=576+2{,}016$.

**Proof.** Half-turn vanishing is the unitarity identity above. A
quarter-turn factor between two distinct sectors is nonzero if and only if
those sectors form one of the four undirected skew edges
$S_3$--$S_6$, $S_3$--$S_7$, $S_6$--$S_7$, and $S_7$--$S_9$.
There are therefore 18 off-diagonal supported triples. Four of them are the
carrier-disjoint triples
$(S_3,S_7,S_9)$, $(S_6,S_7,S_9)$, $(S_9,S_7,S_3)$, and $(S_9,S_7,S_6)$;
Theorem 6.2 forces those routes to vanish.

For the remaining triples, choose one quarter turn $f$ on each of the six
faces. Since $X_{f^{-1}}=-X_f$, reversing either generator changes a routed
product only by a sign. It therefore suffices to check the 36 ordered face
pairs for each triple. In the blockwise joint eigenbases of
\cite{paper1,paper2}, the sector projectors are diagonal selectors, and
clearing the fixed nonzero denominators reduces the corner-permutation (CP)
and edge-permutation (EP) route entries to integer sums. Their exact
nonzero-entry checks split as follows:

| Supported triples outside the four zeros | Witness carrier | Face-pair checks |
|---|---|---|
| $(S_9,S_7,S_9)$ and $(S_7,S_9,S_7)$ | CP | $2\cdot6^2=72$ |
| The other twelve supported triples | EP | $12\cdot6^2=432$ |

For every listed face pair, the indicated carrier product has a nonzero
entry in the selected endpoint rows and columns. Invertible changes of
basis and the cleared nonzero factors preserve nonvanishing. These finite
checks establish survival of all 14 triples for every quarter-turn pair.
Each pair therefore contributes 18 supported triples, 4 zeros, and 14
nonzero routes.
A subset with $q$ quarter turns contributes $q^2$ ordered pairs, which gives
the displayed counts. If $q>0$, the ratio is $2:9$. If the subset contains
only half-turns, then $q=0$ and the ratio is the undefined quotient $0/0$.
$\square$

### Corollary 7.5 (Weighted Two-Ninths Law)

Let $S_Q$ be the twelve quarter-turn generators. Take arbitrary nonnegative
real weights $w_{g,h}\in\mathbb R_{\ge0}$ that may correlate the two generators, but may not
depend on the sector triple. Write

$$
Z_w=\sum_{g,h\in S_Q}w_{g,h}>0.
$$

Then

$$
M_{\mathrm{supported}}=18Z_w,
\qquad
M_{\mathrm{zero}}=4Z_w,
\qquad
M_{\mathrm{nonzero}}=14Z_w,
$$

and therefore

$$
\frac{M_{\mathrm{zero}}}{M_{\mathrm{supported}}}=\frac29.
$$

The two generator positions may use different subsets, and the generators
may carry unequal weights.

**Proof.** By Theorem 7.4, every quarter-turn pair contributes the same 18
supported triples and the same 4 zero triples. Finite-sum distributivity
therefore factors the weighted masses as $18Z_w$, $4Z_w$, and $14Z_w$.
$\square$

The invariance uses weights that are independent of the sector triple.
Weights that depend on the sector triple, or on Frobenius transport
strength, lie outside this corollary.

![Exact fixed-frame classification of the canonical Rubik routes. Six half-turn generators vanish. Each quarter-turn pair has 18 supported sector triples, of which 4 vanish and 14 are nonzero. The four carrier-disjoint triples account for the 576 zero routes in the 18-full family.](../../figures/paper7/fig2_rubik_incidence_census.png)

***

## 8. Promotion Limits

The local incidence theorem resolves only the first matrix-composition gate.
For fixed $i,k,j,g,h$, the following implications are invalid without
additional hypotheses:

| Local datum | Stronger conclusion | Missing promotion condition |
|-------------|---------------------|-----------------------------|
| $A\ne0$, $B\ne0$ | $T_{ikj}^{g,h}\ne0$ | image--kernel nonalignment or rank protection |
| some $T_{ikj}^{g,h}\ne0$ | $W_{ij}^{g,h}\ne0$ | no cancellation in the sum over $k$ |
| $W_{ij}^{g,h}\ne0$ and $W_{ij}^{h,g}\ne0$ | $C_{ij}^{g,h}\ne0$ | no antisymmetric cancellation |
| low-order Lie support | finite or exact $D_{\mathrm{Lie}}(i,j)$ | higher Hall data and closure/saturation certificate |
| high free or structured codimension | rare represented incidence | nondegenerate pullback or transversality of the parameter map |

### Free, structured, and represented incidence

Let a constrained family be parameterized by

$$
\Phi:\Theta
\longrightarrow
\mathcal M_{\mathcal B}.
$$

Its incidence locus is

$$
\Phi^{-1}(Z_{\mathcal B}).
$$

Theorem 6.3 determines the structured-ambient codimension, but not the
dimension of this pullback. A promotion from ambient genericity to a
represented family requires, at minimum, evidence that $\Phi(\Theta)$ is not
contained in $Z_{\mathcal B}$ and a suitable transversality or nondegeneracy
statement on the relevant carrier-rank strata. Symmetry or prescribed support
may force a family into incidence despite high free or structured codimension,
as Corollary 6.5 shows.

***

## 9. Scope of the Results

The incidence dimensions are ambient-relative. The carrier results require
a common decomposition preserved by the declared operators. The exact
$2/9$ law concerns the canonical nine-sector frame and off-diagonal factors
$i\ne k$ and $k\ne j$; weighted rates require positive total quarter-turn
mass $Z_w$.

***

## 10. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite) provides
the Lean formalization, statement-to-source map, exact coefficient tables,
and finite controls under `experiments/paper7/`. The canonical Rubik
calculation uses the fixed inputs of Papers I--III
\cite{paper1,paper2,paper3}; the companion map states the formalized domains.

***

## 11. Conclusion

Rank stratification quantifies the alignment cost in a declared ambient,
while carrier decomposition isolates the blocks in which a product can
survive. The canonical Rubik law comes from a uniform triple classification
across quarter-turn pairs, not from ambient genericity. This uniformity
preserves the $2/9$ rate under sector-independent nonnegative real weights
with positive total quarter-turn mass.
