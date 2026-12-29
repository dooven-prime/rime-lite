# Boolean Support Does Not Determine Commutator Accessibility

### Direct Support, Exact Cancellation, and Low-Depth Hall Bridges

**WuJun Chen**

Independent Researcher

*RIME Paper V, version 3.0. Boolean support, commutator accessibility, and
exact routed and Lie depth saturation.*

***

## Abstract

Generator-indexed Boolean support does not determine commutator support or
first Lie depth. An exact $3\times3$ counterexample preserves every direct
support bit while changing both. We distinguish cancellation of nonzero
products from image--kernel annihilation, give a centered scalar
bracket-emergence criterion, and identify the additional survival condition
for matrix blocks.

For routed depth spaces, we separate activation, span saturation, and
Lie-corner saturation. Carrier bounds and word expansions relate their
dimensions, while exact finite witnesses exhibit cross-carrier locking and
delayed decoupling. In the canonical $228$-dimensional Rubik representation,
exact rank computations over $\mathbb Q(\omega)$, $\omega^2+\omega+1=0$,
give endpoint activation by depth $2$, routed saturation at depth $3$, and
global Lie saturation at depth $6$. The generated image algebra has
dimension $379$, while the adjoint Lie algebra has dimension $122$.
The unique delayed routed corner, $S_4\leftarrow S_4$, is a codimension-one
hyperplane at depth $2$; an explicit equation identifies the cross-carrier
constraint removed at depth $3$. These dimensions also hold over $\mathbb C$.
A separate numerical $S_4$ study illustrates the low-order mechanisms.

**Keywords:** Boolean support; commutators; cancellation; incidence; Lie depth; Rubik.

***

## Notation {.unnumbered}

| Symbol | Meaning |
|--------|---------|
| $V$ | finite-dimensional complex Hilbert space |
| $Q_i$ | orthogonal sector projector, $\sum_iQ_i=I$ |
| $X_g$ | declared skew-Hermitian generator |
| $R_1^g(i,j)$ | direct support of generator $g$ from sector $j$ to sector $i$ |
| $R_1(i,j)$ | aggregate direct support over generators |
| $C_2^{g,h,k}(i,j)$ | Boolean support of the routed projected two-step term through sector $k$ |
| $C_2^X(i,j)$ | aggregate routed-product support over $g,h,k$ |
| $W_2^{g,h}(i,j)$ | full two-letter word support |
| $W_2^X(i,j)$ | aggregate full-word support over $g,h$ |
| $R_2^{g,h}(i,j)$ | projected commutator support |
| $R_2(i,j)$ | aggregate commutator support |
| $D^{(d_{\max})}_{ij}$ | first detected Lie depth up to the declared cutoff |
| $D_{ij}$ | exact first Lie depth, used only when the full Lie closure is certified |
| $\mathcal C_d(i,j)$ | routed depth space from sector $j$ to sector $i$ |
| $r_d(i,j)$ | $\dim\mathcal C_d(i,j)$ |
| $d_{\mathrm{act}}(i,j)$ | activation depth of the routed spaces |
| $d_{\mathrm{sat}}(i,j)$ | span saturation depth of the routed spaces |
| $d_{\mathrm{Lie}}(i,j)$ | Lie accessibility depth of a Lie-active pair |

The direction convention is fixed throughout:

$$
Q_iX_gQ_j\ne0
\quad\Longleftrightarrow\quad
j\longrightarrow i.
$$

Unqualified aliases $R_1$, $R_2$ and $D$ refer to the declared Lie family
$\mathcal X=\{X_g\}$. The associative supports $C_2^X$ and $W_2^X$ remain
separate diagnostics.

## 1. Introduction

Once a sectorization has been fixed, several different notions of
accessibility become available:

$$
\begin{gathered}
\text{direct support}
\ne
\text{projected composition}
\ne
\text{word support},
\\
\text{word support}
\ne
\text{commutator support}
\ne
\text{full Lie depth}.
\end{gathered}
$$

For represented group elements, support-graph paths can fail to survive
projected matrix composition \cite{paper3}. Here the inputs are declared
skew-Hermitian matrices $X_g$, and the first question is whether direct
generator support determines projected commutator support.

The answer is no. Two associative products may be individually nonzero yet
equal, so their signed difference vanishes. Changing one coefficient preserves
every generator support bit while making the commutator nonzero. The same
gap appears in an exact three-sector counterexample.

The low-order classification separates Boolean support, evaluated products,
and signed commutator sums. The dimension-level results then distinguish the
first nonzero routed operator from the completion of its routed span and of
its Lie corner. Exact finite witnesses establish these distinctions; the
$S_4$ study illustrates the low-order mechanisms in a larger system. For the
canonical Rubik representation, the three completion questions have distinct
answers: endpoint activation is complete by depth $2$ \cite{paper20}, the
routed spaces fill a $379$-dimensional image algebra at depth $3$, and the
$122$-dimensional adjoint Lie algebra closes at depth $6$. A single routed
corner accounts for the last missing direction, through an explicit
cross-carrier relation at depth $2$.

Hall bases and free Lie algebras organize nested commutators
\cite{hall1950,reutenauer1993}. Geometric control and structural
controllability supply broader Lie-accessibility settings
\cite{jurdjevic1997,lin1974structural}. Combinatorial matrix theory studies
which properties are visible from support data \cite{brualdiRyser1991}, and
quivers provide a language for labelled paths \cite{schiffler2014}.
Matrix-product survival is elementary linear algebra
\cite{hornJohnson2013}; incidence language is standard algebraic geometry
\cite{harris1992,fulton1998}. Paper III \cite{paper3} separates support
graphs from projected products of represented group elements. The present
paper isolates the corresponding evaluation gap for declared skew-Hermitian
generators. Paper VII v3.0 \cite{paper7} treats the associated image--kernel
incidence and rank-protection conditions.

Section 2 fixes the sectorized data and the low-order objects. Section 3
partitions ordered pairs by $(R_1,R_2)$. Section 4 gives the exact
counterexample. Sections 5 and 6 treat centered scalar emergence and
matrix-product incidence. Section 7 records the $S_4$ case study.
Sections 8 and 9 develop the depth hierarchy and exact Rubik saturation results.
Appendix A lists their $43$ active pairs.

***

## 2. Fixed Sectorized Skew-Hermitian Systems

**Definition 2.1 (Static sectorized system).**

A static sectorized skew-Hermitian system is a triple

$$
\mathcal S=(V,\{Q_i\}_{i\in I},\{X_g\}_{g\in G}),
$$

where $V$ is finite-dimensional, $I$ and $G$ are finite index sets, and

$$
Q_i=Q_i^\ast,
\qquad
Q_iQ_j=\delta_{ij}Q_i,
\qquad
\sum_iQ_i=I,
$$

and every $X_g$ is skew-Hermitian: $X_g^\ast=-X_g$. The generators are
declared input data. If they are constructed from unitary matrices
$\rho(g)$, the logarithm branch is part of the realization. No invariant in
this paper is inferred from $\rho(g)$ without first fixing $X_g$.
Boolean maxima over empty label sets are defined to be zero. Spans and Lie
closures are complex-linear unless another coefficient field is specified.

### Direct support

**Definition 2.2 (Generator-indexed and aggregate direct support).**

Define

$$
R_1^g(i,j)
=
\mathbf 1[Q_iX_gQ_j\ne0],
\qquad
R_1(i,j)
=
\max_{g\in G}R_1^g(i,j).
$$

Because the generators are skew-Hermitian, $R_1^g(i,j)=R_1^g(j,i)$. Ordered
pairs are retained because products are composed from right to left.

### Projected products and word support

For an intermediate sector $k$, define the projected two-step term

$$
T_{g,h,k}(i,j)
=
Q_iX_gQ_kX_hQ_j
$$

and its Boolean support $C_2^{g,h,k}(i,j)=\mathbf 1[T_{g,h,k}(i,j)\ne0]$.
The aggregate routed-product support is
$C_2^X(i,j)=\max_{g,h,k}C_2^{g,h,k}(i,j)$. The full two-letter word block is

$$
Q_iX_gX_hQ_j
=
\sum_kT_{g,h,k}(i,j),
$$

with support $W_2^{g,h}(i,j)=\mathbf 1[Q_iX_gX_hQ_j\ne0]$ and aggregate
$W_2^X(i,j)=\max_{g,h}W_2^{g,h}(i,j)$. A Boolean path in $R_1$ is only a
candidate for $C_2$, and a nonzero $C_2$ term need not determine $W_2$,
because intermediate terms may cancel.

### Commutator support

**Definition 2.3 (Generator-pair and aggregate commutator support).**

Fix an ordering of the finite generator labels. For $g<h$, define

$$
R_2^{g,h}(i,j)
=
\mathbf 1[Q_i[X_g,X_h]Q_j\ne0],
\qquad
R_2(i,j)
=
\max_{g<h}R_2^{g,h}(i,j).
$$

The exact expansion is

$$
Q_i[X_g,X_h]Q_j
=
\sum_k\big(T_{g,h,k}(i,j)-T_{h,g,k}(i,j)\big).
$$

Thus $R_2$ is not a Boolean function of $R_1$, and it is not word support:
it records the signed difference of two word orders.

### Cutoff depth and exact depth

Let $\mathcal L_{\le0}=\operatorname{span}\{X_g:g\in G\}$ and

$$
\mathcal L_{\le d}
=
\mathcal L_{\le d-1}
+
\operatorname{span}\{[X_g,Y]:g\in G,\ Y\in\mathcal L_{\le d-1}\}.
$$

**Definition 2.4 (Cutoff-relative Lie depth).**

For a declared cutoff $d_{\max}$, define

$$
D^{(d_{\max})}_{ij}
=
\min\{d\le d_{\max}:Q_iYQ_j\ne0
\text{ for some }Y\in\mathcal L_{\le d}\}.
$$

If no such $d$ is found, write $D^{(d_{\max})}_{ij}=\mathrm{unreached}$.
If a certified closure $\mathcal L=\operatorname{Lie}\langle X_g\rangle$ is
available, the exact depth $D_{ij}$ is the same minimum over the full
filtration, and $D_{ij}=\infty$ only when $Q_i\mathcal LQ_j=\{0\}$.

***

## 3. Low-Order Support Partition

**Theorem 3.1 (Four low-order support classes).**

Every ordered off-diagonal sector pair belongs to exactly one of the following
classes:

| Class | $R_1(i,j)$ | $R_2(i,j)$ | Meaning |
|-------|--------------|--------------|---------|
| direct-and-bracket supported | 1 | 1 | visible at both declared low-order layers |
| direct-only at bracket layer | 1 | 0 | directly visible; no projected commutator survives |
| bracket-emergent | 0 | 1 | absent from direct support and visible in a commutator |
| unresolved at layers 1--2 | 0 | 0 | absent from both low-order support layers |

**Proof.** The ordered pair $(R_1(i,j),R_2(i,j))$ belongs to
$\{0,1\}^2$, whose four elements are disjoint and exhaustive. $\square$

The class $R_1(i,j)=R_2(i,j)=0$ does not imply that $(i,j)$ is inaccessible
to higher Hall layers.

The Boolean pair does not identify why a commutator vanishes. Two mechanisms
are distinguished here. In cancellation, at least one projected product term
is nonzero, but every relevant signed commutator sum vanishes. In incidence,
a support path has nonzero block factors $A=Q_iX_gQ_k\ne0$ and
$B=Q_kX_hQ_j\ne0$, while $AB=0$, equivalently
$\operatorname{im}(B)\subseteq\ker(A)$. A third possibility is absence of any
two-step support candidate.

***

## 4. Exact Same-Support Counterexample

Let $V=\mathbb C^3$ with coordinate projectors $Q_1,Q_2,Q_3$. Define the real
skew-symmetric matrices

$$
X=
\begin{pmatrix}
0&1&0\\
-1&0&1\\
0&-1&0
\end{pmatrix},
\qquad
Y_0=2X,
\qquad
Y_1=
\begin{pmatrix}
0&2&0\\
-2&0&3\\
0&-3&0
\end{pmatrix}.
$$

At the intermediate sector $2$, the cancellation in $\mathcal S_0$ is visible
termwise:

$$
Q_1XQ_2Y_0Q_3
=
Q_1Y_0Q_2XQ_3
\ne0.
$$

![The exact same-support counterexample. The two systems have identical generator-indexed direct support, but the two projected product orders cancel for $Y_0$ and leave a nonzero commutator block for $Y_1$.](../../figures/paper5/fig1_same_support_counterexample.png)

**Theorem 4.1 (Boolean support does not determine commutator accessibility).**

The systems

$$
\mathcal S_0=(\mathbb C^3,\{Q_i\},\{X,Y_0\}),
\qquad
\mathcal S_1=(\mathbb C^3,\{Q_i\},\{X,Y_1\})
$$

have identical generator-indexed direct support, but their commutator support
differs:

$$
Q_1[X,Y_0]Q_3=0,
\qquad
Q_1[X,Y_1]Q_3\ne0.
$$

The exact Lie depth of the channel $3\to1$ is infinite in $\mathcal S_0$ and
$1$ in $\mathcal S_1$.

**Proof.** The matrices $Y_0$ and $Y_1$ have the same zero pattern as $X$:
both connect sectors $1$ and $2$, and sectors $2$ and $3$, with no direct
$1$--$3$ block. Hence the labelled $R_1$ tensors agree.

Since $Y_0=2X$, one has $[X,Y_0]=0$. The Lie algebra generated by $X$ and
$Y_0$ is $\operatorname{span}\{X\}$, whose $Q_1$--$Q_3$ block is zero. Thus
the exact channel $3\to1$ is absent at every Lie depth.

Direct multiplication gives

$$
[X,Y_1]
=
\begin{pmatrix}
0&0&1\\
0&0&0\\
-1&0&0
\end{pmatrix}.
$$

Therefore $Q_1[X,Y_1]Q_3\ne0$, while the direct $Q_1XQ_3$ and
$Q_1Y_1Q_3$ blocks remain zero. The channel is bracket-emergent at depth $1$.
$\square$

***

## 5. Centered Scalar Bracket Emergence

**Proposition 5.1 (Centered scalar bracket-emergence).**

Assume all sectors are one-dimensional. Fix distinct generators $g,h$, a
source sector $j$, a target sector $i$, and an intermediate sector $k$. Suppose:

1. $R_1(i,j)=0$;
2. $Q_iX_gQ_k\ne0$ and $Q_kX_hQ_j\ne0$;
3. $Q_iX_hQ_k=0$;
4. for every $\ell\ne k$, both
   $Q_iX_gQ_\ell X_hQ_j$ and $Q_iX_hQ_\ell X_gQ_j$ vanish.

Then $Q_i[X_g,X_h]Q_j\ne0$, so $(i,j)$ is bracket-emergent:
$R_1(i,j)=0$ and $R_2(i,j)=1$.

**Proof.** The sector expansion and hypotheses give

$$
Q_i[X_g,X_h]Q_j
=
Q_iX_gQ_kX_hQ_j.
$$

In one dimension the two displayed factors are nonzero scalars, so their
product is nonzero. $\square$

One way to produce the hypotheses is to fix a distinguished center sector
$0$ and define

$$
A_g=\{u:Q_uX_gQ_0\ne0\},
\qquad
B_g=\{u:Q_1X_gQ_u\ne0\}.
$$

Assume $A_a\cap B_a=\varnothing$ for every generator $a$. If
$A_g\cap B_h\ne\varnothing$ for $g\ne h$, then $A_g\not\subseteq A_h$:
otherwise a point of
$A_g\cap B_h$ would lie in $A_h\cap B_h$. Under the remaining hypotheses of
Proposition 5.1, these set relations identify candidate bracket-emergent
pairs. They do not by themselves prove matrix-product survival.

***

## 6. Matrix Products and Incidence

For higher-dimensional sectors, individually nonzero factors need not give a
nonzero product.

**Lemma 6.1 (Image--kernel criterion).**

For composable finite-dimensional linear maps $A$ and $B$,

$$
AB=0
\quad\Longleftrightarrow\quad
\operatorname{im}(B)\subseteq\ker(A).
$$

**Proof.** The equality $AB=0$ holds exactly when $A$ annihilates every vector
in the image of $B$. $\square$

**Lemma 6.2 (Rank protection).**

If $A$ has full column rank and $B\ne0$, then $AB\ne0$. Dually, if $B$ has
full row rank and $A\ne0$, then $AB\ne0$.

**Proof.** Full column rank gives $\ker A=\{0\}$, so Lemma 6.1 would force
$B=0$ if $AB=0$. Full row rank gives $\operatorname{im}B$ equal to the entire
intermediate space, so $AB=0$ would force $A=0$. $\square$

### Free block model versus skew-Hermitian locus

Let $\mathcal M_{\mathrm{free}}(G,\mathbf d)$ be the affine space in which
allowed complex blocks vary independently and forbidden blocks are zero.

**Proposition 6.3 (Conditional exceptional sets in the free block model).**

Fix a projected commutator channel in
$\mathcal M_{\mathrm{free}}(G,\mathbf d)$. If its matrix-valued polynomial is
not identically zero, its vanishing set is a proper algebraic subset. The region
where at least one projected product survives but the commutator cancels is a
constructible subset of that zero set. Similarly, the region where specified
nonzero factors satisfy $AB=0$ is an incidence subset defined by polynomial
product equations alongside open nonzero conditions.

**Proof.** Matrix products and commutators have polynomial entries in the free
block coordinates. A nonzero polynomial cannot vanish on the entire affine
space. Adding nonvanishing conditions removes algebraic subvarieties and hence
produces constructible subsets. $\square$

The proposition applies to the free complex-block model. The skew-Hermitian
realization locus $\mathcal M_{\mathrm{skew}}\subset\mathcal M_{\mathrm{free}}$
has adjoint constraints coupling opposite blocks. Genericity after
intersection with that locus requires a separate argument.

***

## 7. Computational $S_4$ Case Study

The $S_4$ realization illustrates the low-order mechanisms and is not used in
the exact proofs. It is constructed from the regular representation of three
declared permutations. The numerical generators are

$$
X_g
=
\frac{\operatorname{logm}(\rho(g))
-\operatorname{logm}(\rho(g))^\ast}{2}.
$$

The ten sectors are produced in the $24$-dimensional regular representation
by an ordered compression: central class sums first, then three
generator-derived Hermitian operators. Those operators do not commute; the
maximum pairwise commutator norm in the seven-operator registration family is
approximately $26.319$. The procedure therefore defines an order-dependent
orthogonal sector decomposition. The compression tolerance is $10^{-8}$,
and the resulting projectors have ranks $(1,1,3,3,3,3,3,3,2,2)$.
Figure 2 gives the ordered off-diagonal census at support threshold $10^{-8}$.

The two routed- and full-word-supported pairs are $S_4\to S_3$ and
$S_3\to S_4$. For each, $C_2^X=W_2^X=1$ while $R_2=0$. The two word-order
norms are approximately $2.01462$, and the projected commutator residuals are
approximately $6.1\times10^{-15}$. These cancellations are numerical
observations at the declared tolerance.

For cutoff $d_{\max}=3$, the numerical depth census is
$(A_0,A_1,A_2,A_{\mathrm{unreached}})=(10,2,2,76)$. The two entries counted
by $A_2$ are the cancellation channels $S_4\leftrightarrow S_3$; they first
appear through nested commutators. The numerical filtration dimensions at
rounds $0,\dots,5$ are $(3,6,13,21,21,21)$. At rank threshold $10^{-8}$,
augmenting the $21$ retained basis vectors by all $[X_g,L_a]$ columns still
gives numerical rank $21$, with
$\max_{g,a}\operatorname{dist}([X_g,L_a],\operatorname{span}\mathcal L)
=1.344\times10^{-13}$. This is a numerical Lie-span saturation check for the
declared realization.

### Direct-channel product audit

The $48$-product audit covers only target pairs with $R_1(i,j)=1$. All $48$
tested two-step products are nonzero at tolerance $10^{-8}$, and all $48$
are rank-protected on both sides in the sense of Lemma 6.2. The audit is
restricted to already-direct channels.

![Numerical $S_4$ census of the $90$ ordered off-diagonal pairs at threshold $10^{-8}$. Apart from the $10$ direct pairs, all groups have $R_1=0$: $2$ are bracket-emergent, $2$ satisfy $C_2^X=W_2^X=1$ but $R_2=0$, and $76$ have $C_2^X=W_2^X=R_2=0$.](../../figures/paper5/fig2_low_order_channel_separation.png)

***

## 8. Three-Layer Depth Hierarchy

This section lifts the Boolean separation to dimensions, using the routed
depth spaces of Paper XX v2.0 \cite{paper20}. For declared transports $R_g$ and
sector idempotents $Q_i$,

$$
\mathcal C_0(i,j)=\operatorname{span}\{Q_iQ_j\},
\qquad
\mathcal C_{d+1}(i,j)
=
\operatorname{span}\{Q_iR_gM:\ g\in G,\ k\in I,\ M\in\mathcal C_d(k,j)\}.
$$

The transports may be the unitary represented generators $U_g=\rho(g)$, or
the skew-Hermitian generators $X_g$ themselves. Each statement below declares
which family is used. The label $i\leftarrow j$ means target sector $i$ and
source sector $j$.

### Three depths

**Definition 8.1 (Routed dimension, activation depth, span saturation depth).**

Write $r_d(i,j)=\dim\mathcal C_d(i,j)$. The *activation depth* is the first
depth at which the routed space is nonzero,

$$
d_{\mathrm{act}}(i,j)=\min\{d\ge0:\ r_d(i,j)>0\},
$$

and the *span saturation depth* is the first depth at which the routed space
has reached the span of all routed spaces of the pair,

$$
d_{\mathrm{sat}}(i,j)=\min\{d\ge0:\ r_d(i,j)=r_\infty(i,j)\},
\qquad
r_\infty(i,j)=\dim\sum_{d\ge0}\mathcal C_d(i,j).
$$

Each minimum is infinite when its defining set is empty. A pair with
$r_\infty=0$ has $d_{\mathrm{act}}=\infty$ and $d_{\mathrm{sat}}=0$.
When the spaces are nested,
$r_d(i,j)=r_\infty(i,j)$ for all $d\ge d_{\mathrm{sat}}(i,j)$.

**Definition 8.2 (Lie accessibility depth).**

Let $\mathcal L_d$ be the Lie filtration of the declared skew-Hermitian family,
indexed so that $\mathcal L_1=\operatorname{span}\{X_g\}$ and
$\mathcal L_{d+1}=\mathcal L_d+\operatorname{span}\{[X_g,Y]:Y\in\mathcal L_d\}$.
This is the filtration of Definition 2.4 shifted by one:
$\mathcal L_d=\mathcal L_{\le d-1}$. Write
$\ell_d(i,j)=\dim Q_i\mathcal L_dQ_j$ and
$\ell_\infty(i,j)=\dim Q_i\operatorname{Lie}\langle X_g\rangle Q_j$. If
$\ell_\infty(i,j)>0$, the *Lie accessibility depth* is

$$
d_{\mathrm{Lie}}(i,j)=\min\{d\ge1:\ \ell_d(i,j)=\ell_\infty(i,j)\}.
$$

If $\ell_\infty(i,j)=0$, the pair is *Lie-silent*.

| Layer | Question | Object |
|-------|----------|--------|
| Activation depth | When does a nonzero routed operator first appear? | $d_{\mathrm{act}}(i,j)$ |
| Span saturation depth | When have all routed operator directions of the pair appeared? | $d_{\mathrm{sat}}(i,j)$, $r_d(i,j)$ |
| Lie accessibility depth | When has the Lie filtration produced the whole Lie corner? | $d_{\mathrm{Lie}}(i,j)$, $\ell_d(i,j)$ |

A pair can be active while its routed space is still far from its final
dimension. Lie accessibility here means completion of the Lie corner, not
the first nonzero Lie block measured by $D_{ij}$ in Definition 2.4. The Lie
and routed saturation depths refer to different limiting spaces.

### Nesting, carrier bound, and Lie inclusion

**Proposition 8.3 (Nesting monotonicity).**

If $\mathcal C_d(i,j)\subseteq\mathcal C_{d+1}(i,j)$, then
$r_d(i,j)\le r_{d+1}(i,j)$. In particular this holds for every source $j$ and
depth $d$ whenever a sector-return identity applies to the target $i$: some
linear combination of the return blocks $Q_iR_gQ_i$ equals $c\,Q_i$ with
$c\ne0$.

**Proof.** A subspace has dimension at most that of any ambient space. For the
return criterion, $Q_iM=M$ for every routed product $M$ generating $\mathcal C_d(i,j)$, so
$M=c^{-1}\sum_g a_g\,Q_iR_gM$ lies in $\mathcal C_{d+1}(i,j)$. $\square$

**Proposition 8.4 (Universal carrier upper bound).**

Suppose $E=\bigoplus_{b\in B}E_b$ is a carrier decomposition: the carrier
projections $P_b$ are pairwise orthogonal idempotents summing to $I$, and each
$P_b$ commutes with every transport $R_g$ and every sector idempotent $Q_i$.
Let $p_{i,b}=\dim(Q_iE_b)$. Then for every depth $d$,

$$
\boxed{\,r_d(i,j)\ \le\ \sum_{b\in B}p_{i,b}\,p_{j,b}.\,}
$$

**Proof.** Every routed product is a product of transports and sector
idempotents, all of which commute with $P_b$, so it preserves each carrier.
Hence $\mathcal C_d(i,j)$ lies in the carrier corner of operators
$T$ with $T=\sum_bP_bTP_b$, $Q_iT=T$ and $TQ_j=T$. The map sending such a $T$
to its restrictions $Q_jE_b\to Q_iE_b$ is injective, and the space
of all such block families has dimension $\sum_b p_{i,b}p_{j,b}$. $\square$

If every transport and sector operator acts on a carrier as a core operator
tensored with $I_{m_b}$, restriction to the cores is faithful on the routed
spaces. Applying the bound there removes the unused multiplicity factors.

**Proposition 8.5 (Lie corners lie in routed spaces).**

Suppose the Lie generators $X_g$ lie in the span of the transports $R_g$, and
the $Q_i$ are idempotent and sum to $I$. Then

$$
Q_i\mathcal L_dQ_j\ \subseteq\ \sum_{m\le d}\mathcal C_m(i,j).
$$

If in addition the routed spaces are nested, then
$Q_i\mathcal L_dQ_j\subseteq\mathcal C_d(i,j)$ and
$\ell_d(i,j)\le r_d(i,j)$.

**Proof.** A nested commutator of bracket depth $e$ is a linear combination of
products of exactly $e+1$ transports. Inserting the resolution of the identity
between factors writes $Q_i\,R_{g_1}\cdots R_{g_n}Q_j$ as a sum of routed
products of depth $n$. Hence the corner of $\mathcal L_d$ lies in the sum of
$\mathcal C_m(i,j)$ over $1\le m\le d$, and nesting puts that sum inside
$\mathcal C_d(i,j)$. $\square$

The adjoint generators $X_g=(U_g-U_{g^{-1}})/2$ of an inverse-closed unitary
family lie in the span of the transports, so the proposition applies to them.

### Exact finite witnesses

Three small exact models show that the carrier bound and the three layers can
separate.

**Witness A (routed versus Lie saturation).** On $\mathbb Q^4$ let
$S_0=\operatorname{span}\{e_0,e_1\}$, $S_1=\operatorname{span}\{e_2,e_3\}$,
and let the transports be $I$, the $4$-cycle $c=(0\ 1\ 2\ 3)$, $c^{-1}$, and
the transposition $(0\ 2)$, with Lie generator $X=(c-c^{\mathsf T})/2$. For the
off-diagonal pair $0\leftarrow1$,

$$
\bigl(r_d(0,1)\bigr)_{d\ge0}=(0,3,4,4,\dots),
$$

so $d_{\mathrm{act}}=1<2=d_{\mathrm{sat}}$. The Lie algebra is
$\operatorname{span}\{X\}$, and $Q_0\mathcal L_dQ_1$ is one-dimensional at
every Lie depth, strictly below the saturated routed dimension $4$. Thus
$d_{\mathrm{Lie}}=1<d_{\mathrm{sat}}=2$ in this example, whereas Section 9
exhibits the opposite ordering.

**Witness B (cross-carrier lock).** On $\mathbb Q^2$ with one sector, two
one-dimensional carriers and the identity as the only transport,
$r_d=1$ at every depth while $\sum_bp_{0,b}p_{0,b}=2$. The two carriers act
identically, so they cannot be decoupled.

**Witness C (cross-carrier decoupling lag).** On $\mathbb Q^2$ with one
sector, two one-dimensional carriers and transports $I$ and
$\operatorname{diag}(1,2)$, each carrier block of the routed space is
one-dimensional at every depth, while the joint routed space has dimension
$1$ at depth $0$ and dimension $2$ from depth $1$ on. The joint saturation
depth is strictly larger than the carrierwise saturation depth.

***

## 9. Exact Rubik Depth Saturation

This section studies the canonical
$228$-dimensional Rubik data of Papers II, III and XX
\cite{paper2,paper3,paper20}. The representation is realized on the four cores
$\mathrm{cp}$ (dimension $8$), $\mathrm{ep}$ (dimension $12$), $\mathrm{co}$
(dimension $8$, over $\mathbb Q(\omega)$) and $\mathrm{eo}$ (dimension $12$);
the full blocks are $\mathrm{cp}\otimes I_8$, $\mathrm{ep}\otimes I_{12}$,
$\mathrm{co}$ and $\mathrm{eo}$. The nine sectors $S_1,\dots,S_9$ are the
exact sector projectors of Paper II \cite{paper2}. The transports are the
$18$ represented face turns $U_g$. All computations below take place over
$F=\mathbb Q(\omega)$, $\omega^2+\omega+1=0$. Extension of scalars from $F$
to $\mathbb C$ preserves the computed ranks. The Lie filtration uses
$X_g=(U_g-U_{g^{-1}})/2$, with the $1$-based indexing of Definition 8.2;
the six half-turns give $X_g=0$.

### Exact rank certification

For each routed or Lie candidate family, a modular nonzero minor selects
$r$ rows independent over $F$. Writing a row as $x=a+b\omega$, restriction
of scalars sends $x$ to $(a,b)$ and $\omega x$ to $(-b,a-b)$. The selected
rows and their $\omega$-multiples span a $2r$-dimensional rational space.
An exact rational nullspace basis is paired with every candidate row using
integer arithmetic. Vanishing of all pairings proves the matching upper
bound: every candidate belongs to the selected $F$-span. The core basis
inverses and the two averaging-operator diagonalizations are also checked
exactly. The retained three-prime computation supplies a separate regression
check.

### Activation and span saturation

**Theorem 9.1 (Exact routed saturation and image algebra).**

For the canonical Rubik data,

$$
\sum_{i,j}r_d(i,j)=
\begin{cases}
9,&d=0,\\
123,&d=1,\\
378,&d=2,\\
379,&d\ge3.
\end{cases}
$$

All $43$ active pairs activate by depth $2$, and $S_4\leftarrow S_4$ is the
unique pair with routed saturation depth $3$. The unital image algebra
$\mathcal A=\operatorname{alg}_F\langle U_g:g\in G\rangle$ has dimension
$379$, and $\mathcal C_3(i,j)=Q_i\mathcal A Q_j$ for every pair.

**Proof.** The exact checks give all $81$ rank profiles through depth $3$,
with the stated totals. The half-turn average is a nonzero
scalar on every sector, so Proposition 8.3 gives nesting. At depth $3$
each corner reaches its core carrier bound except for the common trivial
sector $S_1$: both trivial cores have the same scalar action, so its diagonal
corner is one-dimensional and its off-diagonal corners vanish.

The commuting quarter- and half-turn averages belong to $\mathcal A$.
Polynomial interpolation in their distinct joint spectral labels therefore
puts every $Q_i$ in $\mathcal A$. Hence all routed products belong to
$\mathcal A$, and their different endpoint corners form a direct sum.
The depth-$3$ total gives $\dim\mathcal A\ge379$. Conversely, the
permutation cores split into their trivial lines and invariant complements
of dimensions $7$ and $11$. Their two trivial lines have a common scalar
action. Together with the $8$- and $12$-dimensional orientation cores, this
gives

$$
\dim\mathcal A\le1+7^2+11^2+8^2+12^2=379.
$$

Thus the depth-$3$ direct sum exhausts $\mathcal A$. Each corner is already
complete, and nesting fixes every subsequent routed space. The pairwise
certificates give the asserted activation and saturation depths. $\square$

Here $\mathcal A$ is the algebra generated by the images in this
$228$-dimensional representation, not the abstract Rubik group algebra.

The joint distribution $(d_{\mathrm{act}},d_{\mathrm{sat}})$ is
$(0,0):3$, $(0,2):5$, $(0,3):1$, $(1,1):6$, $(1,2):14$, $(2,2):14$.
Thus $20$ active pairs satisfy $d_{\mathrm{sat}}>d_{\mathrm{act}}$, while all
$14$ pairs with $d_{\mathrm{act}}=2$ saturate immediately.

### Carrier bounds and the unique decoupling lag

| Pair | $r_\infty$ | $U_{\mathrm{core}}$ | $U_{\mathrm{full}}$ |
|------|-----------|--------------------|--------------------|
| $S_4\leftarrow S_4$ | 8 | 8 | 580 |
| $S_7\leftarrow S_7$ | 36 | 36 | 1890 |
| $S_1\leftarrow S_1$ | 1 | 2 | 208 |

The full-multiplicity bound $U_{\mathrm{full}}$ is valid but loose. With core
dimensions, $42$ of the $43$ active pairs attain $r_\infty=U_{\mathrm{core}}$.
The only strict gap is $S_1\leftarrow S_1$: $U_{\mathrm{core}}=2$ from the
one-dimensional trivial cores $\mathrm{cp}$ and $\mathrm{ep}$, but
$r_\infty=1$, because every group element acts as $+1$ on both trivial cores.
This is the Rubik instance of Witness B.

**Proposition 9.2 (The depth-two cross-carrier hyperplane).**

For $S_4\leftarrow S_4$,

$$
\bigl(r_d(S_4,S_4)\bigr)_{d\ge0}=(1,3,7,8,8,\dots).
$$

The $\mathrm{ep}$ and $\mathrm{co}$ carrier projections each have profile
$(1,3,4,4,4,\dots)$. In the certified joint eigenbases $B_b$, using
coordinates $B_b^{-1}TB_b$, let $A$ be the $2\times2$ block on columns
$8,9$ of $B_{\mathrm{ep}}$ and $B$ the block on columns $4,5$ of
$B_{\mathrm{co}}$, in their recorded order. Then $\mathcal C_2(S_4,S_4)$
is exactly the hyperplane

$$
A_{11}-2A_{12}+2A_{21}-A_{22}
+\sqrt{-3}\,(B_{11}-B_{22})=0,
\qquad \sqrt{-3}=1+2\omega.
$$

**Proof.** The exact corner ranks are $1,3,7,8$, and each carrier projection
has ranks $1,3,4,4$. The rational nullspace of the depth-$2$ joint space
has dimension $2$ after restriction of scalars; its two equations span the
two rational components of the displayed $F$-linear functional. Exact
pairing verifies that functional on the full candidate family. Since it is
nonzero and the joint space has $F$-dimension $7$ in an $8$-dimensional
ambient corner, its kernel is precisely $\mathcal C_2(S_4,S_4)$.
At depth $3$ the rank is $8$, so the constraint disappears. This is the
Rubik instance of Witness C. $\square$

### Lie accessibility lag

**Theorem 9.3 (Exact global Lie saturation).**

The adjoint Lie filtration has dimensions

$$
(\dim\mathcal L_d)_{d=1}^{7}=(6,18,53,95,117,122,122).
$$

Consequently $\operatorname{Lie}_F\langle X_g\rangle$ has dimension $122$
and first saturates at depth $6$.

**Proof.** Exact lower and upper rank checks applied to the six independent
adjoint generators and their iterated brackets give the displayed
dimensions. The filtration is nested by definition. Equality of the
dimensions at depths $6$ and $7$ therefore gives
$\mathcal L_6=\mathcal L_7$, so $\mathcal L_6$ is invariant under every
$\operatorname{ad}X_g$. It contains the generators and hence every further
iterated commutator. Thus it is the full generated Lie algebra. The strict
increase from depth $5$ to $6$ makes the depth sharp. $\square$

Of the $43$ active pairs, $31$ are Lie-silent, including all $14$ pairs with
$d_{\mathrm{act}}=2$ and $S_4\leftarrow S_4$. The $12$ Lie-active pairs all
have $d_{\mathrm{sat}}=2$, and each satisfies
$d_{\mathrm{Lie}}>d_{\mathrm{sat}}$. The notation $S_i\leftrightarrow S_j$
denotes both ordered corners; routed profiles are in Appendix A.

| Corner(s) | $\ell_d$ profile | $\ell_\infty$ | $d_{\mathrm{Lie}}$ |
|-----------|------------------|---------------|--------------------|
| $S_3\leftrightarrow S_6$ | $(3,6,9,15,18,18)$ | 18 | 5 |
| $S_3\leftrightarrow S_7$, $S_6\leftrightarrow S_7$ | $(3,9,18,18)$ | 18 | 3 |
| $S_3\leftarrow S_3$, $S_6\leftarrow S_6$ | $(3,3,6,6)$ | 6 | 3 |
| $S_7\leftrightarrow S_9$ | $(2,8,15,18,18)$ | 18 | 4 |
| $S_7\leftarrow S_7$ | $(6,12,15,18,18)$ | 18 | 4 |
| $S_9\leftarrow S_9$ | $(6,9,9,12,12)$ | 12 | 4 |

Every Lie corner lies in the saturated routed space. On
$S_7\leftarrow S_7$, $S_3\leftarrow S_3$, $S_6\leftarrow S_6$ and
$S_9\leftarrow S_9$ the Lie corner is strictly smaller than the saturated
routed space. The dimensions of all projected Lie corners sum to $186$,
whereas the global Lie algebra has dimension $122$. The corners therefore
cannot be prescribed independently: even equality of one Lie corner with
its routed corner does not remove the global cross-corner constraints.

![Exact Rubik depth scales over $\mathbb Q(\omega)$ and $\mathbb C$. (a) Sharp global completion depths. (b) The joint $S_4\leftarrow S_4$ span compared with the sum of its two carrier-projection dimensions: at depth $2$, both projections have dimension $4$ but the joint space has dimension $7$. (c) Saturation depths of the $12$ Lie-active corners, distinct from global Lie closure at depth $6$.](../../figures/paper5/fig3_rubik_three_layer_depth.png)

***

## 10. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite) provides
the Lean formalization of the general algebraic results and finite witnesses,
the characteristic-zero rank certificates for Section 9, and reproduction
instructions under `experiments/paper5/`. The companion also retains the
three-prime regression and numerical $S_4$ controls.
`FORMALIZATION_MAP.v3.md` gives the statement-to-source correspondence.

***

## 11. Conclusion

Signed cancellation and image--kernel annihilation explain distinct losses
between Boolean paths and Lie accessibility. At the dimension level, carrier
bounds constrain routed spans, but neither first activation nor carrierwise
saturation determines the completion of the joint space. Lie-corner
saturation measures a further, different limit. In the canonical Rubik
representation these distinctions yield exact completion depths $2$, $3$
and $6$: all endpoint pairs appear before all routed directions, and the
full Lie algebra closes later still. The depth-two hyperplane identifies
the precise cross-carrier freedom responsible for the unique routed lag.

## Appendix A: Exact Rubik Pair Profiles

The table lists the $43$ active ordered pairs $S_i\leftarrow S_j$ in the
system of Section 9, over $F$ or $\mathbb C$ (target $i$, source $j$). Profiles are trimmed
after stabilization. Section 9 lists the $12$ Lie-active corners and their
$1$-based profiles; the other $31$ active pairs are Lie-silent.

**Table A.1: Activation, span saturation, and core carrier bounds.**

\small
\begin{longtable}{@{}lcccc@{}}
\toprule
Pair & $r_d$ profile & $d_{\mathrm{act}}$ & $d_{\mathrm{sat}}$ & $U_{\mathrm{core}}$ \\
\midrule
\endfirsthead
\toprule
Pair & $r_d$ profile & $d_{\mathrm{act}}$ & $d_{\mathrm{sat}}$ & $U_{\mathrm{core}}$ \\
\midrule
\endhead
$S_1\leftarrow S_1$ & $(1)$ & 0 & 0 & 2 \\
$S_2\leftarrow S_2$ & $(1, 3, 4)$ & 0 & 2 & 4 \\
$S_2\leftarrow S_3$ & $(0, 0, 6)$ & 2 & 2 & 6 \\
$S_2\leftarrow S_5$ & $(0, 2)$ & 1 & 1 & 2 \\
$S_2\leftarrow S_6$ & $(0, 3, 6)$ & 1 & 2 & 6 \\
$S_2\leftarrow S_7$ & $(0, 0, 6)$ & 2 & 2 & 6 \\
$S_3\leftarrow S_2$ & $(0, 0, 6)$ & 2 & 2 & 6 \\
$S_3\leftarrow S_3$ & $(1, 6, 18)$ & 0 & 2 & 18 \\
$S_3\leftarrow S_4$ & $(0, 0, 6)$ & 2 & 2 & 6 \\
$S_3\leftarrow S_5$ & $(0, 0, 3)$ & 2 & 2 & 3 \\
$S_3\leftarrow S_6$ & $(0, 5, 18)$ & 1 & 2 & 18 \\
$S_3\leftarrow S_7$ & $(0, 6, 18)$ & 1 & 2 & 18 \\
$S_4\leftarrow S_3$ & $(0, 0, 6)$ & 2 & 2 & 6 \\
$S_4\leftarrow S_4$ & $(1, 3, 7, 8)$ & 0 & 3 & 8 \\
$S_4\leftarrow S_6$ & $(0, 3, 6)$ & 1 & 2 & 6 \\
$S_4\leftarrow S_7$ & $(0, 0, 12)$ & 2 & 2 & 12 \\
$S_4\leftarrow S_9$ & $(0, 3, 6)$ & 1 & 2 & 6 \\
$S_5\leftarrow S_2$ & $(0, 2)$ & 1 & 1 & 2 \\
$S_5\leftarrow S_3$ & $(0, 0, 3)$ & 2 & 2 & 3 \\
$S_5\leftarrow S_5$ & $(1)$ & 0 & 0 & 1 \\
$S_5\leftarrow S_6$ & $(0, 3)$ & 1 & 1 & 3 \\
$S_5\leftarrow S_7$ & $(0, 0, 3)$ & 2 & 2 & 3 \\
$S_6\leftarrow S_2$ & $(0, 3, 6)$ & 1 & 2 & 6 \\
$S_6\leftarrow S_3$ & $(0, 5, 18)$ & 1 & 2 & 18 \\
$S_6\leftarrow S_4$ & $(0, 3, 6)$ & 1 & 2 & 6 \\
$S_6\leftarrow S_5$ & $(0, 3)$ & 1 & 1 & 3 \\
$S_6\leftarrow S_6$ & $(1, 6, 18)$ & 0 & 2 & 18 \\
$S_6\leftarrow S_7$ & $(0, 6, 18)$ & 1 & 2 & 18 \\
$S_7\leftarrow S_2$ & $(0, 0, 6)$ & 2 & 2 & 6 \\
$S_7\leftarrow S_3$ & $(0, 6, 18)$ & 1 & 2 & 18 \\
$S_7\leftarrow S_4$ & $(0, 0, 12)$ & 2 & 2 & 12 \\
$S_7\leftarrow S_5$ & $(0, 0, 3)$ & 2 & 2 & 3 \\
$S_7\leftarrow S_6$ & $(0, 6, 18)$ & 1 & 2 & 18 \\
$S_7\leftarrow S_7$ & $(1, 12, 36)$ & 0 & 2 & 36 \\
$S_7\leftarrow S_8$ & $(0, 0, 3)$ & 2 & 2 & 3 \\
$S_7\leftarrow S_9$ & $(0, 5, 18)$ & 1 & 2 & 18 \\
$S_8\leftarrow S_7$ & $(0, 0, 3)$ & 2 & 2 & 3 \\
$S_8\leftarrow S_8$ & $(1)$ & 0 & 0 & 1 \\
$S_8\leftarrow S_9$ & $(0, 3)$ & 1 & 1 & 3 \\
$S_9\leftarrow S_4$ & $(0, 3, 6)$ & 1 & 2 & 6 \\
$S_9\leftarrow S_7$ & $(0, 5, 18)$ & 1 & 2 & 18 \\
$S_9\leftarrow S_8$ & $(0, 3)$ & 1 & 1 & 3 \\
$S_9\leftarrow S_9$ & $(1, 12, 18)$ & 0 & 2 & 18 \\
\bottomrule
\end{longtable}
\normalsize
