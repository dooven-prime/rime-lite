# Collision Geometry of Joint Spectra

### Affine Branch Arrangements, Exact Finite Censuses, and the Exact Rubik Spectral Quotient

**WuJun Chen**

Independent Researcher

*RIME Paper IV, version 3.0. Affine collision quotients of fixed joint spectra,
an exact nine-point census, and its Rubik operator realization.*

***

## Abstract

For a fixed finite joint spectrum, an affine observable can merge distinct
joint eigenvalue pairs into a single spectral layer. We describe these
mergers as collision quotients of
$L_\alpha(q,h)=\alpha q+(1-\alpha)h$. The collision parameters form a finite
set, branch order is constant between consecutive collisions, and a
commuting-Hermitian realization identifies each quotient class with a direct
sum of joint eigenspaces. Rational coordinates give rational collision
parameters; a rectangular family has a single adjustable interior collision.
For the weighted nine-point arrangement $P_9$, the $36$ unordered pairs split
into $2$ parallel, $10$ interior, $15$ endpoint, and $9$ exterior pairs. Its
five interior critical parameters are $2/7$, $2/5$, $1/2$, $2/3$, and $4/5$,
with layer-count drops $1,2,2,3,1$. Thus $2/3$ is the unique interior
maximal-drop point, merging S5, S6, S7 and, separately, S8, S9. Exact
certificates for the 228-dimensional Rubik representation identify all
interpolation eigenspaces with these collision classes; the canonical
18-generator average has six exact layers. Numerical clustering supplies a
separate stability check. The collision triangle on S5, S6, S7 has the exact
direct-support chain S5--S6--S7. A diagonal counterexample shows that scalar
collision adjacency alone determines neither generator transport nor
projected composition.

**Keywords:** joint spectrum; affine branch arrangement; spectral quotient;
commuting Hermitian operators; finite collision census; Rubik group.

***

## Notation {.unnumbered}

| Symbol | Meaning |
|--------|---------|
| $P=\{p_i\}_{i=1}^N$ | fixed finite set of distinct points $p_i=(q_i,h_i)$ |
| $L_\alpha(q,h)$ | $\alpha q+(1-\alpha)h$ |
| $\lambda_i(\alpha)$ | affine branch $L_\alpha(p_i)$ |
| $\mathcal C(P)$ | finite collision set in $\mathbb R$ |
| $i\sim_\alpha j$ | equality $L_\alpha(p_i)=L_\alpha(p_j)$ |
| $P/\!\sim_\alpha$ | collision quotient at $\alpha$ |
| $N_P(\alpha)$ | number of quotient classes |
| $\Delta_P(\alpha)$ | layer-count drop $|P|-N_P(\alpha)$ |
| $m_{\mathrm{pair}}(\alpha)$ | number of colliding unordered pairs at $\alpha$ |
| $P_9$ | explicit weighted nine-point rational arrangement |
| $Q,H$ | commuting Hermitian operators in the exact general theory |
| $Q_{\mathrm{num}},H_{\mathrm{num}}$ | complex128 Rubik QT/HT implementations in Section 6 |
| $A_{18}$ | canonical 18-generator Rubik average |
| $E_i,Q_i$ | exact joint eigenspace and its orthogonal projector |
| $I$ | identity operator on the stated space |

***

## 1. Introduction

A joint spectrum resolves more information than the spectrum of one weighted
average. For commuting Hermitian operators $Q,H$, the pair $(q_i,h_i)$ on a
joint eigenspace becomes the scalar
$\lambda_i(\alpha)=\alpha q_i+(1-\alpha)h_i$ for
$A(\alpha)=\alpha Q+(1-\alpha)H$. Distinct pairs can therefore become
indistinguishable at particular parameters. The questions are which labels
merge, how their multiplicities combine, and how their order changes between
collisions.

For a fixed finite arrangement, these questions reduce to an affine branch
calculation. Sections 2--4 give the collision formula, chamberwise constancy,
the spectral direct-sum interpretation, and an adjustable rectangular example.
Section 5 gives the full pair census, quotient classes, weights and chamber
orders for a nine-point rational arrangement $P_9$. Section 7 identifies this
arrangement with the exact Rubik joint spectrum and obtains every
interpolation eigenspace, including the six layers of the canonical average.
The numerical registration in Section 6 checks stability of a floating-point
implementation; it is not a premise of the exact identification.

The quotient records equality of scalar values. Transport concerns a separate
operator family acting between the resolved spaces. Section 8 distinguishes
these objects by an exact diagonal counterexample and an exact
triangle-versus-chain comparison in the Rubik representation.

### Related work

Simultaneous diagonalization and joint eigenspaces are standard matrix
analysis \cite{hornJohnson2013}. With a fixed commuting pair, the eigenvalue
branches are affine; general Hermitian pencils and noncommuting
perturbations instead belong to the broader setting of perturbation theory
\cite{kato1995perturbation,vonNeumannWigner1929}. The equalities
$L_\alpha(p_i-p_j)=0$ are one-dimensional sections of a hyperplane
arrangement \cite{orlikTerao1992}. Here this framework yields an explicit
collision quotient and a complete weighted finite census.

Association schemes provide another setting for commuting semisimple
algebras and primitive idempotents \cite{bannaiIto1984,godsil1993}; their
quotients require additional equitable-partition structure
\cite{godsilMartin1995quotients}. The collision quotient considered here uses
only equality of the affine spectral values. It does not require an
association-scheme structure.

The Rubik case uses represented group-algebra averages in the finite-group
and cubie setting \cite{serre1977,joyner2008}. The exact block spectra and
joint-spectral interface are supplied by \cite{paper1,paper2}, while
projected compositions and their image--kernel obstructions are studied in
\cite{paper3}. The general finite-point results below use no Rubik data.

***

## 2. Finite Collision Arrangements

**Definition 2.1 (Affine branch arrangement).**

Let $P=\{p_i=(q_i,h_i)\}_{i=1}^N\subset\mathbb R^2$ be finite with distinct
points. For $\alpha\in\mathbb R$, define

$$
L_\alpha(q,h)=\alpha q+(1-\alpha)h,
\qquad
\lambda_i(\alpha)=L_\alpha(p_i).
$$

Thus

$$
\lambda_i(\alpha)=h_i+\alpha(q_i-h_i).
$$

**Definition 2.2 (Collision set and quotient).**

The collision set is

$$
\mathcal C(P)
=
\{\alpha\in\mathbb R:
\lambda_i(\alpha)=\lambda_j(\alpha)
\text{ for some }i\ne j\}.
$$

At fixed $\alpha$, define

$$
i\sim_\alpha j
\quad\Longleftrightarrow\quad
\lambda_i(\alpha)=\lambda_j(\alpha).
$$

The partition $P/\!\sim_\alpha$ is the collision quotient. Write

$$
N_P(\alpha)=|P/\!\sim_\alpha|,
\qquad
\Delta_P(\alpha)=N-N_P(\alpha).
$$

**Definition 2.3 (Pair multiplicity and quotient drop).**

Let $C_1,\ldots,C_r$ be the non-singleton classes of
$P/\!\sim_\alpha$. Define

$$
m_{\mathrm{pair}}(\alpha)
=
\sum_{a=1}^r\binom{|C_a|}{2},
\qquad
\Delta_P(\alpha)
=
\sum_{a=1}^r(|C_a|-1).
$$

These two quantities are distinct. For example, a triple collision contributes
three pair equalities but only two units of layer-count drop.

**Definition 2.4 (Branch order).**

For $\alpha\notin\mathcal C(P)$, the values $\lambda_i(\alpha)$ are distinct.
Their descending order defines the branch order at $\alpha$. A chamber is a
connected component of $\mathbb R\setminus\mathcal C(P)$.

The quotient partition is discrete on every chamber. The branch order is the
additional datum that distinguishes neighboring chambers.

***

## 3. General Collision--Quotient Theorem

**Theorem 3.1 (Finite collision arrangement).**
\label{thm:paper4-general-collision}

Let $P=\{(q_i,h_i)\}_{i=1}^N\subset\mathbb R^2$ be a finite set of distinct
points.

1. If the branches $i$ and $j$ have different slopes, they collide at the
   unique parameter

   $$
   \alpha_{ij}
   =
   \frac{h_j-h_i}
   {(q_i-h_i)-(q_j-h_j)}.
   $$

2. If the slopes agree, the distinct branches are parallel and never collide.
3. The collision set $\mathcal C(P)$ is finite.
4. On each chamber of $\mathbb R\setminus\mathcal C(P)$, the quotient is
   discrete and the strict branch order is constant.
5. At a critical parameter, the non-singleton collision classes are exactly
   the non-singleton connected components of the graph whose edges are the pairs satisfying
   $\alpha_{ij}=\alpha$.

**Proof.** Equality of two branches gives

$$
h_i+\alpha(q_i-h_i)
=
h_j+\alpha(q_j-h_j).
$$

If the coefficient of $\alpha$ is nonzero, solving for $\alpha$ yields the
displayed formula and guarantees uniqueness. If the coefficient is zero, the
slopes agree. The distinctness of the points then implies $h_i\ne h_j$, so the
parallel affine functions never meet. Because there are only $\binom N2$
pairs, the collision set is finite.

Outside $\mathcal C(P)$, every difference
$\lambda_i-\lambda_j$ is nonzero. Its sign is continuous and therefore
constant on each connected chamber. Consequently, the strict branch order
remains constant within each chamber. At a critical parameter, equality is
transitive; thus, the equality classes correspond exactly to the connected
components of the equal-label graph. $\square$

**Theorem 3.2 (Spectral layers as collision classes).**
\label{thm:paper4-spectral-quotient}

Let $Q,H$ be exactly commuting Hermitian operators on a finite-dimensional
complex Hilbert space. Let

$$
V=\bigoplus_{i=1}^N E_i,
\qquad
Q|_{E_i}=q_iI,
\qquad
H|_{E_i}=h_iI,
$$

where equal joint eigenvalue pairs have already been combined. Then the
eigenspaces of

$$
A(\alpha)=\alpha Q+(1-\alpha)H
$$

are precisely

$$
\bigoplus_{i\in C}E_i,
\qquad
C\in P/\!\sim_\alpha.
$$

**Proof.** On $E_i$, the operator $A(\alpha)$ acts by the scalar
$L_\alpha(q_i,h_i)$. Two joint eigenspaces belong to the same eigenspace of
$A(\alpha)$ exactly when their scalar values agree. $\square$

Section 7 verifies these hypotheses for the Rubik instance.

***

## 4. Rational Arrangements

**Proposition 4.1 (Rational collision parameters).**
\label{prop:paper4-rational-collisions}

If $P\subset\mathbb Q^2$ is finite, every finite collision parameter belongs
to $\mathbb Q$.

**Proof.** The collision formula uses subtraction and division by a nonzero
rational number. $\square$

**Proposition 4.2 (Rectangular control family).**
\label{prop:paper4-rectangular-family}

For $a,b>0$, let

$$
P_{\mathrm{rect}}(a,b)
=
\{p_{00}=(0,0),\ p_{10}=(a,0),\ p_{01}=(0,b),\ p_{11}=(a,b)\}.
$$

The unique collision parameter in the open interval $(0,1)$ is

$$
\alpha_\ast=\frac{b}{a+b}.
$$

At $\alpha_\ast$, the only non-singleton quotient class is
$\{p_{10},p_{01}\}$, so $N_{P_{\mathrm{rect}}}(\alpha_\ast)=3$ and
$\Delta_{P_{\mathrm{rect}}}(\alpha_\ast)=1$. At every other parameter in $(0,1)$,
the four branch values are distinct. If $a,b\in\mathbb Q_{>0}$, then
$\alpha_\ast\in\mathbb Q$.

**Proof.** The four branches are

$$
0,\qquad \alpha a,\qquad (1-\alpha)b,\qquad
\alpha a+(1-\alpha)b.
$$

For $0<\alpha<1$, the first is strictly smaller and the last strictly larger
than both middle branches. The middle branches agree exactly when
$\alpha a=(1-\alpha)b$, which gives the displayed value. Rationality follows
immediately when $a$ and $b$ are rational. $\square$

Varying $a,b$ places the unique interior collision at any prescribed point
of $(0,1)$.

***

## 5. Exact Nine-Point Census

Define the following weighted rational arrangement independently of any
operator realization:

$$
P_9
=
\{(S_i,d_i,q_i,h_i):1\le i\le9\}.
$$

| Label | Weight $d_i$ | $q_i$ | $h_i$ | $q_i-h_i$ | $L_{2/3}(q_i,h_i)$ |
|-------|---------------|-------|-------|-------------|--------------------|
| S1 | 20 | $1$ | $1$ | $0$ | $1$ |
| S2 | 2 | $5/6$ | $1$ | $-1/6$ | $8/9$ |
| S3 | 39 | $5/6$ | $2/3$ | $1/6$ | $7/9$ |
| S4 | 26 | $1/2$ | $1$ | $-1/2$ | $2/3$ |
| S5 | 1 | $1/3$ | $1$ | $-2/3$ | $5/9$ |
| S6 | 39 | $1/2$ | $2/3$ | $-1/6$ | $5/9$ |
| S7 | 66 | $2/3$ | $1/3$ | $1/3$ | $5/9$ |
| S8 | 8 | $0$ | $1$ | $-1$ | $1/3$ |
| S9 | 27 | $1/3$ | $1/3$ | $0$ | $1/3$ |

The weights sum to $228$. In this section, they are attached integer weights;
their interpretation as operator ranks belongs to the exact Rubik
identification in Section 7.

![The nine labelled points of $P_9$. Dashed chords mark the nontrivial $L_{2/3}$ quotient classes.](../../figures/paper4/fig1_joint_spectral_points.png)

**Theorem 5.1 (Exact nine-point census).**
\label{thm:paper4-nine-point-census}

For the displayed rational arrangement:

1. the $36$ unordered pairs split into $2$ parallel, $10$ interior,
   $15$ endpoint, and $9$ exterior pairs;
2. the interior collision set on $[0,1]$ is

   $$
   \{2/7,2/5,1/2,2/3,4/5\};
   $$

3. the critical quotient data are given in the following table;
4. $\alpha=2/3$ is the unique **interior** parameter maximizing the
   layer-count drop $\Delta_P$.

| $\alpha$ | Classes | $N_P(\alpha)$ | $\Delta_P(\alpha)$ | $m_{\mathrm{pair}}(\alpha)$ |
|----------|---------|----------------|----------------------|----------------------------------|
| $0$ | S1=S2=S4=S5=S8; S3=S6; S7=S9 | 3 | 6 | 12 |
| $2/7$ | S3=S8 | 8 | 1 | 1 |
| $2/5$ | S3=S5; S6=S8 | 7 | 2 | 2 |
| $1/2$ | S3=S4; S7=S8 | 7 | 2 | 2 |
| $2/3$ | S5=S6=S7; S8=S9 | 6 | 3 | 4 |
| $4/5$ | S4=S7 | 8 | 1 | 1 |
| $1$ | S2=S3; S4=S6; S5=S9 | 6 | 3 | 3 |

**Proof.** Appendix A lists all
$\binom92=36$ pairs, their exact $\alpha_{ij}$ values, and their classifications.
The table contains $2$ parallel, $10$ interior, $15$ endpoint, and $9$ exterior
pairs. Grouping equal interior values yields
$\{2/7,2/5,1/2,2/3,4/5\}$. Direct substitution of the nine displayed points at
the seven parameters in the critical table produces the quotient classes,
sizes, drops, and pair multiplicities. The interior drops are $1,2,2,3,1$, so the
interior maximum is uniquely attained at $2/3$. Every step uses only the
displayed rational coordinates and the collision formula. $\square$

**Corollary 5.2 (Exact weighted quotient).**
\label{cor:paper4-weighted-quotient}

At $\alpha=2/3$, the weighted quotient of $P_9$ is

| Value | Members | Total weight |
|-------|---------|--------------|
| $1$ | S1 | 20 |
| $8/9$ | S2 | 2 |
| $7/9$ | S3 | 39 |
| $2/3$ | S4 | 26 |
| $5/9$ | S5, S6, S7 | 106 |
| $1/3$ | S8, S9 | 35 |

**Proof.** Sum the displayed weights over the classes in Theorem 5.1.
In particular, $1+39+66=106$ and $8+27=35$. $\square$

### Chamber order on the unit interval

Every open chamber has nine distinct values. The descending branch orders are:

| Chamber | Descending order |
|---------|------------------|
| $(0,2/7)$ | S1, S2, S4, S5, S8, S3, S6, S7, S9 |
| $(2/7,2/5)$ | S1, S2, S4, S5, S3, S8, S6, S7, S9 |
| $(2/5,1/2)$ | S1, S2, S4, S3, S5, S6, S8, S7, S9 |
| $(1/2,2/3)$ | S1, S2, S3, S4, S5, S6, S7, S8, S9 |
| $(2/3,4/5)$ | S1, S2, S3, S4, S7, S6, S5, S9, S8 |
| $(4/5,1)$ | S1, S2, S3, S7, S4, S6, S5, S9, S8 |

![Affine branches of $P_9$ and the five interior critical parameters. The largest interior layer-count drop occurs at $2/3$.](../../figures/paper4/fig2_affine_branch_arrangement.png)

![Interior collision graph of $P_9$. Red edges have label $2/3$ and form the exact triple class S5=S6=S7 together with S8=S9. Gray dashed edges mark the other exact interior collisions of the displayed arrangement.](../../figures/paper4/fig3_collision_graph.png)

***

## 6. Computational Rubik Registration

In the declared $228$-dimensional complex128 cubie realization, define

$$
Q_{\mathrm{num}}=\mathrm{QT}_{\mathrm{all}},
\qquad
H_{\mathrm{num}}=\mathrm{HT}_{\mathrm{all}}.
$$

The generator counts give the definitional identity

$$
A_{18}
=
\frac{12Q_{\mathrm{num}}+6H_{\mathrm{num}}}{18}
=
\frac23Q_{\mathrm{num}}+\frac13H_{\mathrm{num}}.
$$

The following computation checks the numerical realization against $P_9$.
Its exact operator counterpart is treated in Section 7.

### Registration algorithm

For each declared clustering tolerance $\tau$, the registration is the following
deterministic numerical procedure. First diagonalize $Q_{\mathrm{num}}$ and
partition its ordered numerical eigenvalues into clusters by the absolute rule

$$
|\widehat q_j-\widehat q_i|<\tau,
$$

where $\widehat q_i$ is the first eigenvalue in the cluster. Within each
resulting $Q_{\mathrm{num}}$ eigenspace, diagonalize the restricted
$H_{\mathrm{num}}$ and apply the same absolute rule. The resulting orthonormal
basis $B_i$ defines

$$
P_i=B_iB_i^\ast,
\qquad
\widehat q_i=\frac{\operatorname{tr}(B_i^\ast Q_{\mathrm{num}}B_i)}{\dim B_i},
\qquad
\widehat h_i=\frac{\operatorname{tr}(B_i^\ast H_{\mathrm{num}}B_i)}{\dim B_i}.
$$

Thus the representative is a mean Rayleigh scalar and the rank is the number
of orthonormal basis columns. The nine raw coordinate pairs are then matched
one-to-one to the predeclared set $P_9$ by a Hungarian assignment with cost

$$
d_\infty((q,h),(q',h'))=\max\{|q-q'|,|h-h'|\}.
$$

The procedure is deterministic and compares the raw coordinates with the
predeclared table, without rational reconstruction.

**Computational Certificate 6.1 (Registered QT/HT clusters).**
\label{cert:paper4-rubik-registration}

In the declared complex128 construction, the registration algorithm above
produces nine clusters with coordinate-matched ranks

$$
(20,2,39,26,1,39,66,8,27).
$$

Their raw scalar coordinates match the rational coordinates of $P_9$. The
maximum raw-to-table discrepancy across the QT, HT, and $A_{18}$ coordinates is

$$
9.992\times10^{-16}.
$$

The principal numerical diagnostics are:

| Diagnostic | Frobenius residual |
|------------|--------------------|
| $Q_{\mathrm{num}}-Q_{\mathrm{num}}^\ast$ | $2.73\times10^{-16}$ |
| $H_{\mathrm{num}}-H_{\mathrm{num}}^\ast$ | $0$ |
| $[Q_{\mathrm{num}},Q_{\mathrm{num}}^\ast]$ | $3.17\times10^{-18}$ |
| $[H_{\mathrm{num}},H_{\mathrm{num}}^\ast]$ | $0$ |
| $[Q_{\mathrm{num}},H_{\mathrm{num}}]$ | $3.77\times10^{-16}$ |
| $A_{18}-(2Q_{\mathrm{num}}+H_{\mathrm{num}})/3$ | $2.94\times10^{-17}$ |
| $\max_i\|P_i^2-P_i\|_F$ | $1.087\times10^{-14}$ |
| $\max_i\|P_i-P_i^\ast\|_F$ | $6.314\times10^{-16}$ |
| $\max_{i<j}\|P_iP_j\|_F$ | $4.782\times10^{-15}$ |
| $\|\sum_iP_i-I\|_F$ | $2.229\times10^{-14}$ |
| maximum rank--trace discrepancy | $1.421\times10^{-14}$ |
| maximum joint-eigen residual | $8.661\times10^{-15}$ |

For $\tau\in\{10^{-6},10^{-8},10^{-10},10^{-12}\}$, the audit returns nine
clusters with the same coordinate-matched label--rank pairs, zero coordinate
and projector drift relative to $\tau=10^{-10}$ at printed precision, and
minimum normalized trace overlap

$$
\min_i\frac{\operatorname{tr}(P_i(\tau)P_i(10^{-10}))}{\operatorname{rank}P_i}
=0.9999999999999983.
$$

The predeclared arrangement has the exact separation

$$
\min_{i\ne j}\|p_i-p_j\|_\infty=\frac16.
$$

The complete tolerance certificate appears in Appendix B.

This certificate concerns numerical stability and proximity for the stated
dtype, clustering rule and tolerances. Machine-zero residuals are not exact
identities. S1--S9 in this computation denote the registered joint clusters;
Section 7 identifies their exact operator counterparts independently.

***

## 7. Exact Rubik Interpretation

Use the exact cubie representation $\rho$ and generator conventions of
\cite{paper1,paper2} on

$$
V=V_{\mathrm{cp}}\oplus V_{\mathrm{ep}}\oplus
V_{\mathrm{co}}\oplus V_{\mathrm{eo}},
\qquad
\dim V=64+144+8+12=228.
$$

Let $S_Q$ and $S_H$ be the twelve quarter turns and six half turns,
respectively, and define

$$
Q=\frac1{12}\sum_{g\in S_Q}\rho(g),\qquad
H=\frac16\sum_{g\in S_H}\rho(g),\qquad
A_{18}=\frac1{18}\sum_{g\in S_Q\cup S_H}\rho(g).
$$

These are exact operators, distinct from their complex128 implementations
in Section 6. Write $E_i=\ker(Q-q_iI)\cap\ker(H-h_iI)$, with labels from
the displayed $P_9$ table.

**Proposition 7.1 (Exact operator admissibility; R1).**
\label{prop:paper4-operator-admissibility}

The exact operators
$Q=\mathrm{QT}_{\mathrm{all}}$ and $H=\mathrm{HT}_{\mathrm{all}}$ are
Hermitian and commute:

$$
Q=Q^\ast,\qquad H=H^\ast,\qquad [Q,H]=0.
$$

**Proof.** Each generator matrix $\rho(g)$ is a direct sum of permutation,
signed-permutation, and monomial blocks with unimodular phase $\omega$, and
$\rho(g)^\ast=\rho(g^{-1})$. Inversion preserves $S_Q$ and $S_H$, so
reindexing the two averages gives $Q^\ast=Q$ and $H^\ast=H$.
The exact block matrices satisfy $QH=HQ$, as certified in
\cite{paper1,paper2}; the companion supplies the corresponding finite matrix
identities. $\square$

**Proposition 7.2 (Exact labelled joint decomposition; R2).**
\label{prop:paper4-joint-decomposition}

There is an orthogonal
decomposition

$$
V=\bigoplus_{i=1}^{9}E_i
$$

such that $\dim E_i=d_i$, $Q|_{E_i}=q_iI$, and $H|_{E_i}=h_iI$, with the
labelled triples $(d_i,q_i,h_i)$ exactly equal to the displayed $P_9$ table.
No other pair $(q,h)$ has a nonzero joint eigenspace.

**Proof.** The certificates in \cite{paper1,paper2} give $\dim E_i=d_i$.
Distinct joint labels differ for at least one of the Hermitian operators in
Proposition 7.1, so their joint eigenspaces are orthogonal. The
dimensions sum to $20+2+39+26+1+39+66+8+27=228=\dim V$, hence the sum of the
nine spaces is all of $V$, and the sum is internal. The
scalar actions hold by definition of $E_i$. A joint eigenspace with a label
outside $P_9$ is orthogonal to every $E_i$, hence to $V$, and is zero.
$\square$

**Proposition 7.3 (Exact averaging identity; R3).**
\label{prop:paper4-averaging-identity}

The exact canonical average
satisfies

$$
A_{18}=\frac{2Q+H}{3}.
$$

**Proof.** Splitting the eighteen terms into $S_Q$ and $S_H$ gives
$A_{18}=(12Q+6H)/18$. Hence $A(2/3)=A_{18}$. $\square$

The same affine formulas define $A(\alpha)$ and $L_\alpha$ for complex
$\alpha$ as well.

**Theorem 7.4 (Exact interpolation eigenspaces).**
\label{thm:paper4-interpolation-eigenspaces}

For every $\alpha,\lambda\in\mathbb C$,

$$
\ker\bigl(A(\alpha)-\lambda I\bigr)
=
\bigoplus_{i:\,L_\alpha(q_i,h_i)=\lambda}E_i ,
$$

and the dimension is the sum of the $d_i$ over the same sectors. In
particular, $\lambda$ is an eigenvalue of $A(\alpha)$ exactly when it is a
value of $L_\alpha$ on $P_9$.

**Proof.** By Proposition 7.2 every vector decomposes uniquely as a sum of components in the
$E_i$, and $A(\alpha)$ multiplies the $i$-th component by $L_\alpha(q_i,h_i)$.
Independence of the $E_i$ then forces every component whose scalar differs from
$\lambda$ to vanish. Conversely, any sum of components with scalar
$\lambda$ lies in the displayed kernel. This proves both the subspace
identity and the dimension formula. $\square$

**Corollary 7.5 (Exact Rubik collision quotient).**
\label{cor:paper4-exact-rubik}

The eigenspace partition of $A_{18}$ is the direct-sum partition induced by
the $L_{2/3}$ collision quotient of $P_9$:

$$
\begin{aligned}
\ker(A_{18}-I)&=E_1,
& \ker(A_{18}-\tfrac89I)&=E_2,\\
\ker(A_{18}-\tfrac79I)&=E_3,
& \ker(A_{18}-\tfrac23I)&=E_4,\\
\ker(A_{18}-\tfrac59I)&=E_5\oplus E_6\oplus E_7,
& \ker(A_{18}-\tfrac13I)&=E_8\oplus E_9.
\end{aligned}
$$

where the subscript of $E$ is the $P_9$ label. In particular, the exact
eigenvalues and eigenspace dimensions are

$$
(1,20),\ (8/9,2),\ (7/9,39),\ (2/3,26),\ (5/9,106),\ (1/3,35),
$$

and $4/9$ is not an eigenvalue.

**Proof.** Apply Theorem 7.4 at $\alpha=2/3$, using Proposition 7.3 and
Corollary 5.2. The six listed values exhaust the branches on $P_9$ and do
not include $4/9$. $\square$

**Corollary 7.6 (Exact interpolation spectra at critical parameters).**
\label{cor:paper4-critical-spectra}

At $\alpha=0$,
$\alpha=1$, and at each interior critical parameter $2/7$, $2/5$, $1/2$,
$2/3$, $4/5$ of Theorem 5.1, the eigenspace partition of
$A(\alpha)=\alpha Q+(1-\alpha)H$ is the $L_\alpha$ collision quotient of
$P_9$, with the quotient classes of Theorem 5.1 and multiplicities equal to the
summed $P_9$ weights. For example, $A(0)=H$ has eigenvalues $1,2/3,1/3$ with
multiplicities $57,78,93$, and $A(1)=Q$ has eigenvalues
$1,5/6,2/3,1/2,1/3,0$ with multiplicities $20,41,66,65,28,8$.

**Proof.** Evaluate the classes in Theorem 5.1 and sum their weights by
Theorem 7.4. Corollary 7.5 gives the case $\alpha=2/3$. $\square$

The orthogonal projectors $Q_i$ onto $E_i$ are primitive in the represented algebra
$\mathbb C[Q,H]$. Indeed, for each $j\ne i$, choose
$\ell_{ij}(q,h)\in\{q,h\}$ that separates $p_i$ from $p_j$. Then

$$
Q_i=
\prod_{j\ne i}
\frac{\ell_{ij}(Q,H)-\ell_{ij}(q_j,h_j)I}
{\ell_{ij}(q_i,h_i)-\ell_{ij}(q_j,h_j)}
$$

is the identity on $E_i$ and zero on every other $E_j$. Thus
$\mathbb C[Q,H]=\bigoplus_i\mathbb C Q_i$. Primitivity here is relative
to this algebra, not to larger commuting extensions in $\operatorname{End}(V)$.

## 8. Collision Adjacency and Transport

Collision adjacency depends only on equality of projected scalar values.
Transport and composition require an additional labelled operative family and
its projected blocks. The distinction already has an exact negative control.

**Proposition 8.1 (Diagonal negative control).**
\label{prop:paper4-diagonal-negative-control}

Let $P=\{(q_i,h_i)\}_{i=1}^N$ be any finite arrangement with a nontrivial
collision $i\sim_\alpha j$. On $V=\mathbb C^N$, let $Q$ and $H$ be diagonal
with diagonal entries $q_i$ and $h_i$, and let every operator in a declared
operative family $\mathcal Y$ be diagonal in the same basis. Then the collision
edge $i\text{--}j$ is present, while every off-diagonal direct-support block
and every projected composition between distinct sectors is zero.

**Proof.** For the coordinate projectors $P_i$, diagonality gives
$P_iYP_j=0$ whenever $i\ne j$ and $Y\in\mathcal Y$. Every projected product
with distinct endpoint sectors contains such a diagonal off-sector block and
therefore vanishes. The equality $L_\alpha(q_i,h_i)=L_\alpha(q_j,h_j)$ is
unchanged because it depends only on $Q$ and $H$. $\square$

Thus collision adjacency alone implies neither transport adjacency nor a
nonzero routed composition. The exact Rubik representation also exhibits a
collision without direct transport.

### Triangle versus chain

**Proposition 8.2 (Exact Rubik triangle versus support chain).**
\label{prop:paper4-triangle-support}

Let $Q_i$ be the exact joint projectors of Section 7 and let
$S=S_Q\cup S_H$ be the eighteen face turns. At $\alpha=2/3$, the collision
graph on S5, S6, S7 is the complete triangle, whereas its direct-support
graph is exactly the chain

$$
S5\text{--}S6\text{--}S7,
$$

In particular,

$$
Q_7\rho(g)Q_5=0\qquad\text{for every }g\in S.
$$

**Proof.** Theorem 5.1 gives the collision class $\{S5,S6,S7\}$ at
$\alpha=2/3$, hence all three collision edges. The exact ten-edge census in
\cite{paper2} contains S5--S6 and S6--S7 but not S5--S7. By the definition
of direct support, each adjacent pair has a nonzero projected block for
some face turn, while every block from S5 to S7 vanishes. Inverse-closure
of $S$ makes the direct-support graph symmetric. $\square$

The direct vanishing in Proposition 8.2 does not decide the two-step blocks

$$
Q_7\rho(g_2)Q_6\rho(g_1)Q_5,\qquad g_1,g_2\in S.
$$

Both endpoint sectors have EO support \cite{paper2}, so they do not satisfy
the disjoint-physical-block hypothesis of the locality zero criterion.
The finite census in \cite{paper3} covers that disjoint-support case, so
determining these products requires a separate image--kernel calculation.
Merging sectors likewise requires recomputing projected blocks and their
products at the new resolution.

***

## 9. Claim Status and Boundary

The exact classification and its numerical controls have the following scope.

| Claim | Status |
|-------|--------|
| Finite collision formula, chambers and rationality | Theorem |
| Spectral direct sums for a fixed commuting Hermitian pair | Theorem |
| Rectangular family and complete weighted $P_9$ census | Theorem |
| Exact Rubik joint decomposition and interpolation eigenspaces | Theorem |
| Numerical QT/HT clusters match $P_9$ to declared residuals | Computational Certificate |
| Collision adjacency does not generally imply transport or composition | Theorem |
| Rubik collision triangle differs from its exact direct-support chain | Theorem |

The arrangement and the operator pair are fixed throughout. If the operators
themselves vary, applying the classification requires establishing the joint
decomposition at each parameter and controlling any continuation of its
projectors. Neither moving spectral walls nor preservation of transport under
coarse-graining follows from the fixed collision quotient.

***

## 10. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite)
provides the companion under `experiments/paper4/`. Its Lean sources use
fixed Paper I and Paper II inputs \cite{paper1,paper2} to establish
the exact Rubik interpolation and the finite $P_9$ census.
`FORMALIZATION_MAP.v3.md` gives the statement-to-source correspondence; the
companion README indexes the numerical controls, retained registration data,
locked dependencies and reproduction commands.

***

## 11. Conclusion

Affine branch collisions turn a fixed joint spectrum into an explicit family
of quotient partitions. For $P_9$, the complete pair census explains why
$\alpha=2/3$ merges nine joint sectors into six averaging eigenspaces and is
the unique interior parameter of maximal layer-count drop. The exact Rubik
realization identifies these combinatorial classes with actual operator
eigenspaces, yet its collision triangle on S5, S6, S7 has only a chain of
direct-support edges. Collision geometry, direct transport and projected
composition therefore retain distinct information.

***

## Appendix A: Complete Pair Certificate

This appendix gives a human-checkable certificate for Theorem 5.1. For each
unordered pair, the entry is obtained by substituting the displayed rational
coordinates into Theorem 3.1. A dash means equal slopes and hence no finite
collision. The four tables contain all $36$ pairs exactly once.

### Parallel pairs

| Pair | $\alpha_{ij}$ | Classification |
|------|----------------|----------------|
| S1--S9 | -- | parallel |
| S2--S6 | -- | parallel |

### Interior pairs

| Pair | $\alpha_{ij}$ | Classification |
|------|----------------|----------------|
| S3--S4 | $1/2$ | interior |
| S3--S5 | $2/5$ | interior |
| S3--S8 | $2/7$ | interior |
| S4--S7 | $4/5$ | interior |
| S5--S6 | $2/3$ | interior |
| S5--S7 | $2/3$ | interior |
| S6--S7 | $2/3$ | interior |
| S6--S8 | $2/5$ | interior |
| S7--S8 | $1/2$ | interior |
| S8--S9 | $2/3$ | interior |

### Endpoint pairs

| Pair | $\alpha_{ij}$ | Classification |
|------|----------------|----------------|
| S1--S2 | $0$ | endpoint |
| S1--S4 | $0$ | endpoint |
| S1--S5 | $0$ | endpoint |
| S1--S8 | $0$ | endpoint |
| S2--S3 | $1$ | endpoint |
| S2--S4 | $0$ | endpoint |
| S2--S5 | $0$ | endpoint |
| S2--S8 | $0$ | endpoint |
| S3--S6 | $0$ | endpoint |
| S4--S5 | $0$ | endpoint |
| S4--S6 | $1$ | endpoint |
| S4--S8 | $0$ | endpoint |
| S5--S8 | $0$ | endpoint |
| S5--S9 | $1$ | endpoint |
| S7--S9 | $0$ | endpoint |

### Exterior pairs

| Pair | $\alpha_{ij}$ | Classification |
|------|----------------|----------------|
| S1--S3 | $2$ | exterior |
| S1--S6 | $-2$ | exterior |
| S1--S7 | $2$ | exterior |
| S2--S7 | $4/3$ | exterior |
| S2--S9 | $4$ | exterior |
| S3--S7 | $2$ | exterior |
| S3--S9 | $-2$ | exterior |
| S4--S9 | $4/3$ | exterior |
| S6--S9 | $2$ | exterior |

The counts are therefore $2+10+15+9=36$. Grouping the ten interior rows by
their exact parameter gives multiplicities $1,2,2,4,1$ at
$2/7,2/5,1/2,2/3,4/5$, respectively. The quotient-class table in Theorem 5.1
then follows by transitive closure at each common parameter.

***

## Appendix B: Registration Stability Certificate

The baseline registration uses $\tau=10^{-10}$. Across all four tested
tolerances, coordinate matching to $P_9$ returns the same label--rank list

$$
(\mathrm{S1},20),(\mathrm{S2},2),(\mathrm{S3},39),(\mathrm{S4},26),
(\mathrm{S5},1),(\mathrm{S6},39),(\mathrm{S7},66),(\mathrm{S8},8),
(\mathrm{S9},27).
$$

The projector comparison uses the labels assigned by the global
$d_\infty$ matching, not a sorted rank census.

| $\tau$ | Clusters | Label--rank stable | Max $d_\infty$ match to $P_9$ | Max coordinate drift |
|--------|----------|--------------------|-----------------------------------|----------------------|
| $10^{-6}$ | 9 | yes | $9.992\times10^{-16}$ | $0$ |
| $10^{-8}$ | 9 | yes | $9.992\times10^{-16}$ | $0$ |
| $10^{-10}$ | 9 | yes | $9.992\times10^{-16}$ | $0$ |
| $10^{-12}$ | 9 | yes | $9.992\times10^{-16}$ | $0$ |

| $\tau$ | Max projector drift in Frobenius norm | Min normalized overlap |
|--------|-----------------------------------------|------------------------|
| $10^{-6}$ | $0$ | $0.9999999999999983$ |
| $10^{-8}$ | $0$ | $0.9999999999999983$ |
| $10^{-10}$ | $0$ | $0.9999999999999983$ |
| $10^{-12}$ | $0$ | $0.9999999999999983$ |

Zeros denote values returned in floating-point complex128 arithmetic, not exact
symbolic identities. The overlap is

$$
\frac{\operatorname{tr}(P_i(\tau)P_i(10^{-10}))}
{\operatorname{rank}P_i}.
$$

The accompanying numerical record specifies the clustering rule, matching
metric, dtype and implementation inputs.
