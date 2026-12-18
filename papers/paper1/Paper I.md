# Spectral Sector Decomposition in the Rubik's Cube Representation

### Exact Canonical Spectrum and a Conditional Rationality Criterion

**WuJun Chen**

Independent Researcher

*RIME Paper I, version 3.0. Exact block spectra, a one-sided full-group
eigenvalue bound, and conditional arithmetic criteria for the Rubik average.*

## Abstract

We determine the exact spectrum of the uniform 18-face-turn average on the
228-dimensional Rubik cubie representation. Its four invariant blocks yield
six eigenvalues $1,8/9,7/9,2/3,5/9,1/3$, with multiplicities
$20,2,39,26,106,35$; in particular, $4/9$ is absent. Hamming-scheme and
face-incidence reductions give the permutation-block spectra, while exact
change-of-basis certificates determine the orientation blocks. A nonzero
$8/9$ eigenvector transfers by a matrix coefficient to the full right walk,
giving the one-sided bound $\lambda_2\ge8/9$, with eigenvalues ordered by
value. Separately, an eigenspace compression-trace identity gives a
conditional rationality criterion. The canonical face partition fails its
stronger partwise-integrality hypothesis, so that criterion does not explain
the canonical rational values. Numerical projector checks and a broken-face
comparison complement the exact results. A Lean companion verifies the
finite spectra and the stated full-group lower bound.

**Keywords:** finite-group averaging; Rubik's cube; exact spectrum;
eigenspace compression; rationality

## 1. Introduction

Averaging group elements in a finite-dimensional representation can produce
far fewer eigenvalues than the ambient dimension suggests. For the Rubik
cubie representation, four natural invariant blocks have total dimension
228, yet the uniform average of the 18 face turns has only six distinct
eigenvalues. We determine their exact multiplicities and separate two
questions: how the block structure reduces the spectral calculation, and
what additional arithmetic information would imply rational eigenvalues.

The permutation blocks admit short combinatorial reductions. Corner
positions form a binary cube, and edge positions are controlled by their
incidence with faces. Exact joint eigenbasis identities handle the two
orientation blocks and assemble the full census. The edge-orientation
eigenvalue $8/9$ also has a full-group consequence: a matrix-coefficient
construction produces a right-walk eigenfunction and hence a lower bound
for the second-largest eigenvalue.

The arithmetic question uses compression to an eigenspace of the average.
Its trace identity equates rationality of an eigenvalue with rationality of
one total compression-trace sum. Integrality on every part of a predeclared
generator partition is a stronger sufficient condition. For the canonical
face partition, the relevant sums fail that condition, even though ordinary
generator traces are integral. A numerical broken-face comparison further
illustrates the distinction between invariant block structure and spectral
arithmetic.

Association schemes provide the permutation-block background
\cite{bannaiIto1984,godsil1993}: the CP reduction uses $H(3,2)$ and the EP
reduction uses edge--face incidence. Finite-group representation theory and
averaging operators supply the general setting
\cite{serre1977,curtisReiner1962,diaconis1988}; cubie conventions and the
18-move metric follow \cite{joyner2008,kociemba1992,rokicki2013diameter}.
The representation-theoretic viewpoint on Cayley-graph spectra is classical
\cite{babai1979}. Here it yields a specific full-walk eigenvalue from an
exact four-block census, while the arithmetic criterion remains conditional.

## 2. Setting and Notation

### Notation

| Symbol | Meaning |
|--------|---------|
| $G$, $S$ | Finite group and nonempty inverse-closed generating set |
| $\rho$, $V$ | Finite-dimensional unitary representation and its space |
| $A=|S|^{-1}\sum_{s\in S}\rho(s)$ | Averaging operator |
| $E_\lambda$, $P_\lambda$ | Eigenspace of $A$ and its orthogonal projector |
| $V_\lambda=\operatorname{im}P_\lambda$ | Spectral layer |
| $\chi_\lambda(s)=\operatorname{Tr}(P_\lambda\rho(s)P_\lambda)$ | Eigenspace compression trace |
| $\mathrm{cp},\mathrm{ep},\mathrm{co},\mathrm{eo}$ | Corner/edge permutation and orientation blocks |
| $k=9(1-\lambda)$ | Canonical 18-move eigenvalue label |
| $J$ | Edge--face incidence matrix |

**Spectral layer.**\label{def:spectral-layer} A layer is an eigenspace
$V_\lambda=\operatorname{im}P_\lambda$ of the averaging operator, rather
than an assumed $G$-invariant subrepresentation. In the canonical
228-dimensional realization the six layers are
$V_1,V_{8/9},V_{7/9},V_{2/3},V_{5/9},V_{1/3}$.

### Concrete conventions

The Cartesian axes are $+X=R$, $+Y=U$, and $+Z=F$. In zero-based indexing,
the corner order is
$$
(\mathrm{URF},\mathrm{UFL},\mathrm{ULB},\mathrm{UBR},
 \mathrm{DFR},\mathrm{DLF},\mathrm{DBL},\mathrm{DRB}),
$$
and the edge order is
$$
(\mathrm{UR},\mathrm{UF},\mathrm{UL},\mathrm{UB},\mathrm{RF},\mathrm{LF},
 \mathrm{LB},\mathrm{RB},\mathrm{DR},\mathrm{DF},\mathrm{DL},\mathrm{DB}).
$$

The literal generator order is the lexicographic product
$$
(a,s,t)\in(0,1,2)\times(-1,+1)\times(-1,+1,2),
$$
with $t$ varying fastest. For a quarter-step sign $\varepsilon\in\{-1,1\}$,
the coordinate rotations on the selected face are
$$
\begin{aligned}
R_0^\varepsilon(x,y,z)&=(x,\varepsilon z,-\varepsilon y),\\
R_1^\varepsilon(x,y,z)&=(-\varepsilon z,y,\varepsilon x),\\
R_2^\varepsilon(x,y,z)&=(\varepsilon y,-\varepsilon x,z).
\end{aligned}
$$
This fixes the sign convention independently of face notation.

For a generator $g$, the column indexed by source position $i$ has its one
nonzero permutation entry in row $\sigma_g(i)$. Orientation-block entries
are $\omega^{\Delta_c(g,i)}$ and $(-1)^{\Delta_e(g,i)}$, where
$\omega=(-1+\sqrt{-3})/2$ with $\sqrt{-3}=i\sqrt{3}$. The CP and EP
position cores lift by tensoring with $I_8$ and $I_{12}$. The block order is
CP, EP, CO, EO. In the oriented-position actions used for word equality, the
same input acts by $(i,a)\mapsto(\sigma_g(i),a+\Delta(g,i))$, modulo three
for corners and modulo two for edges. In an execution-order word, the first
listed generator acts first. The full cube group is generated by these
permutations, without additional center orientations.

The companion supplies the exact position and orientation-increment tables
for all 18 generators. It verifies their agreement with the geometric
action above and with the declared four-block construction.

The representation space $V = \mathbb{C}^{228}$ decomposes into four $G$-invariant blocks:
$$V = V_{\mathrm{cp}} \oplus V_{\mathrm{ep}} \oplus V_{\mathrm{co}} \oplus V_{\mathrm{eo}},\qquad 64 + 144 + 8 + 12 = 228,$$
laid out in cp $\to$ ep $\to$ co $\to$ eo order. The generator set $S$ is the 18 standard face-turn generators ($S = S^{-1}$).

### Abstract setting

Let $G$ be a finite group and let $\rho:G\to\mathrm{GL}(V)$ be a finite-dimensional unitary representation. Let $S\subseteq G$ be a nonempty finite inverse-closed generating set, meaning $S=S^{-1}$. Define the averaging operator
$$
A = \frac{1}{|S|} \sum_{s\in S} \rho(s) \in \operatorname{End}(V).
$$

### Proposition 2.1 (Inverse-Closure Hermiticity)

For a unitary representation $\rho$, inverse closure $S=S^{-1}$ is sufficient for the averaging operator $A=|S|^{-1}\sum_{s\in S}\rho(s)$ to be Hermitian.

**Proof.** Since $\rho$ is unitary, $\rho(s)^\dagger=\rho(s^{-1})$ for every $s\in G$. The adjoint of $A$ is
$$
A^\dagger = \frac{1}{|S|}\sum_{s\in S}\rho(s)^\dagger = \frac{1}{|S|}\sum_{s\in S}\rho(s^{-1}) = \frac{1}{|S|}\sum_{t\in S^{-1}}\rho(t).
$$
Hence $S=S^{-1}$ implies $A^\dagger=A$. The converse need not hold for an arbitrary representation because distinct group-algebra coefficients can have the same represented operator. $\square$

## 3. Block Structure and the Canonical Census

### Proposition 3.1 (Eigenspace Compression-Trace Identity)

For every eigenvalue $\lambda$ of $A$ with orthogonal projector $P_{\lambda}$
onto $E_{\lambda}$,
$$
\lambda = \frac{1}{d_{\lambda}}\cdot\frac{1}{|S|}\sum_{s\in S}\chi_{\lambda}(s),
\qquad
\chi_{\lambda}(s) := \operatorname{Tr}(P_{\lambda}\rho(s)P_{\lambda}),
\qquad d_{\lambda} = \dim E_{\lambda}.
$$

The quantity
$\chi_{\lambda}(s)$ is the trace on $E_{\lambda}$ of the compression
$P_{\lambda}\rho(s)P_{\lambda}$. It is not the character of a restricted
subrepresentation unless $E_{\lambda}$ is $\rho(G)$-invariant. Cyclicity and
$P_{\lambda}^2=P_{\lambda}$ give
$\operatorname{Tr}(P_{\lambda}\rho(s)P_{\lambda})
=\operatorname{Tr}(P_{\lambda}\rho(s))$.

**Proof.**

Since $AP_{\lambda}=\lambda P_{\lambda}$, taking traces gives
$$
\operatorname{Tr}(AP_{\lambda}) = \lambda\cdot\operatorname{Tr}(P_{\lambda})=\lambda d_{\lambda}.
$$
On the other hand, by linearity of the trace,
$$
\operatorname{Tr}(AP_{\lambda})
= \frac{1}{|S|}\sum_{s\in S}\operatorname{Tr}(P_{\lambda}\rho(s)P_{\lambda})
= \frac{1}{|S|}\sum_{s\in S}\chi_{\lambda}(s).
$$
Combining the two identities yields the claim. $\square$

### Theorem 3.2 (Block Compatibility Lemma)

\label{thm:block-compatibility-lemma}

Let $A$ be Hermitian on a finite-dimensional Hilbert space, and let

$$
V = \bigoplus_{i=1}^{k} V_i,
$$

be an orthogonal decomposition with block projectors $P_i$. If
$[P_i,A]=0$ for every $i$, then each spectral projector $P_{\lambda}$ of $A$
satisfies

$$
P_{\lambda} = \bigoplus_{i=1}^{k} P_{\lambda,i}, \qquad P_{\lambda,i} := P_i P_{\lambda} P_i.
$$

Equivalently, $P_{\lambda}$ commutes with every block projector:
$[P_{\lambda},P_i]=0$ for all $i$.

**Proof.**

The commutation hypotheses imply that $A$ is block diagonal:
$A=\bigoplus_i A_i$, where $A_i=A|_{V_i}$. By Lagrange interpolation on
the distinct eigenvalues, $P_{\lambda}$ is a polynomial in $A$. It therefore
commutes with every $P_i$ and is block diagonal, giving the stated formula.
$\square$

**Rubik specialization.** Each cubie-type block is $\rho(G)$-invariant, so its
projector commutes with every $\rho(g)$ and hence with the average $A$.

### Corollary 3.3 (Blockwise Spectral Projectors)

For each block $V_i$, the restricted projector $P_{\lambda,i}$ is an orthogonal projector on $V_i$ satisfying $P_{\lambda,i}^2 = P_{\lambda,i}$, $P_{\lambda,i}^* = P_{\lambda,i}$, and $P_{\lambda,i} A_i = A_i P_{\lambda,i} = \lambda P_{\lambda,i}$ whenever $P_{\lambda,i} \neq 0$.

**Proof.** Compress $P_\lambda^2=P_\lambda$, $P_\lambda^*=P_\lambda$ and
$AP_\lambda=P_\lambda A=\lambda P_\lambda$ to $V_i$, using the commutation
in Theorem~\ref{thm:block-compatibility-lemma}. $\square$

### Theorem 3.4 (Block Spectral Union)

\label{thm:block-spectral-union}

If $V=\bigoplus_B V_B$ and every
$V_B$ is $A$-invariant, then
$$
\operatorname{Spec}(A)=\bigcup_B\operatorname{Spec}(A_B),\qquad
A_B=A|_{V_B}.
$$
This is a set-theoretic union. When an eigenvalue occurs in multiple blocks,
its eigenspace in the direct-sum representation is the direct sum of those
block eigenspaces.

**Proof.** The orthogonal block decomposition implies
$A=\bigoplus_B A_B$. Hence
$\det(tI-A)=\prod_B\det(tI_B-A_B)$, which gives the spectral union.
$\square$

### Proposition 3.5 (Exact Canonical Rubik Census)

\label{prop:exact-rubik-census}
For the standard 18-generator Rubik realization, the four full block spectra
with multiplicities are:

| Block | Dimension | Spectrum with multiplicities |
|:-----:|:---------:|:-----------------------------|
| cp | 64 | $1^{(8)},(5/9)^{(24)},(1/3)^{(32)}$ |
| ep | 144 | $1^{(12)},(7/9)^{(36)},(2/3)^{(24)},(5/9)^{(72)}$ |
| co | 8 | $(2/3)^{(2)},(5/9)^{(3)},(1/3)^{(3)}$ |
| eo | 12 | $(8/9)^{(2)},(7/9)^{(3)},(5/9)^{(7)}$ |

The full represented spectrum is
$$
\operatorname{Spec}(A)=\{1,8/9,7/9,2/3,5/9,1/3\}
$$
with multiplicities $20,2,39,26,106,35$, respectively. In particular,
$4/9$ is absent.

The reduced CP and EP position averages have dimensions 8 and 12. The full
CP and EP blocks tensor these operators with
identity operators of dimensions 8 and 12, respectively, so their eigenvalue
multiplicities are multiplied by those factors. The CO and EO certificates
act on the full orientation blocks of dimensions 8 and 12.

**Proof.** The block reductions in Section 4 use the declared four-block
representation. For CP and EP,
explicit finite change-of-basis matrices and inverse witnesses diagonalize the
reduced integer-scaled position averages; the tensor identities account for
the orientation multiplicities in the full blocks. For CO and EO, the
certificates diagonalize the full orientation operators. The corner-orientation
calculation uses doubled matrices over $\mathbb Z[\sqrt{-3}]$ before transport
to the complex block; the other certificates use integer entries. Exact
eigenbasis and inverse identities give the diagonal labels and their
multiplicities. Theorem~\ref{thm:block-spectral-union} then gives the full
228-dimensional characteristic polynomial and census. $\square$

![The six exact canonical spectral layers, their dimensions and block support.](../../figures/paper1/fig1_spectral_collapse_v3.pdf)

## 4. Exact Block Spectra

The 228-dimensional space decomposes into four $\rho(G)$-invariant blocks:

$$
V = V_{\mathrm{cp}} \oplus V_{\mathrm{ep}} \oplus V_{\mathrm{co}} \oplus V_{\mathrm{eo}},
$$

with dimensions 64, 144, 8, and 12, respectively. By Theorem~\ref{thm:block-compatibility-lemma}, each eigenspace projector splits as

$$
P_{\lambda} = P_{\lambda,\mathrm{cp}} \oplus P_{\lambda,\mathrm{ep}} \oplus P_{\lambda,\mathrm{co}} \oplus P_{\lambda,\mathrm{eo}}.
$$

### Permutation blocks

The generators act by permutation matrices on $V_{\mathrm{cp}}$ and
$V_{\mathrm{ep}}$. Both spectra admit exact combinatorial reductions on the
position factors.

#### Corner-permutation reduction

Write

$$
\rho_{\mathrm{cp}}(s)=P_8(s)\otimes I_8,
\qquad
S_8=\sum_{s\in S}P_8(s).
$$

Identify the eight corner positions with the binary hypercube $Q_3$, and let
$A_r$ be its distance-$r$ adjacency matrix. Entrywise counting of the 18 face
turns yields

$$
S_8=9I+2A_1+A_2.
$$

Indeed, a corner has nine fixed contributions; distance-one corners receive
two transitions, distance-two corners one, and antipodal corners none. For
$u\in\{0,1\}^3$, the character $v_u(x)=(-1)^{u\cdot x}$ is a common
eigenvector.

The eigenvalues depend only on $w=|u|$:

| $w$ | multiplicity | $A_1$ | $A_2$ | $S_8$ |
|---:|---:|---:|---:|---:|
| 0 | 1 | 3 | 3 | 18 |
| 1 | 3 | 1 | $-1$ | 10 |
| 2 | 3 | $-1$ | $-1$ | 6 |
| 3 | 1 | $-3$ | 3 | 6 |

Therefore

$$
\operatorname{Spec}(A_{\mathrm{cp}})
=\{1^{(8)},(5/9)^{(24)},(1/3)^{(32)}\},
\qquad A_{\mathrm{cp}}=\frac1{18}S_8\otimes I_8.
$$

#### Edge-permutation reduction

Let $J\in\{0,1\}^{12\times6}$ be the edge--face incidence matrix. Every edge
belongs to two faces and every face contains four edges. With
$\rho_{\mathrm{ep}}(s)=P_{12}(s)\otimes I_{12}$, entrywise counting gives

$$
S_{12}:=\sum_{s\in S}P_{12}(s)=10I+JJ^*,
\qquad
J^*J=4I+A_{\mathrm{oct}},
$$

where $A_{\mathrm{oct}}$ is the adjacency matrix of the octahedron graph on
the six faces. Its standard graph spectrum \cite{brouwerHaemers2012} gives

$$
\operatorname{Spec}(A_{\mathrm{oct}})
=\{4^{(1)},0^{(3)},(-2)^{(2)}\},
$$

the nonzero spectrum of $JJ^*$ is $\{8^{(1)},4^{(3)},2^{(2)}\}$, with an
additional six-dimensional kernel. Hence

$$
\operatorname{Spec}(S_{12})
=\{18^{(1)},14^{(3)},12^{(2)},10^{(6)}\},
$$

and therefore

$$
\operatorname{Spec}(A_{\mathrm{ep}})
=\{1^{(12)},(7/9)^{(36)},(2/3)^{(24)},(5/9)^{(72)}\},
\qquad A_{\mathrm{ep}}=\frac1{18}S_{12}\otimes I_{12}.
$$

### Proposition 4.1 (Corner-Orientation Spectrum)

\label{prop:co-spectrum}
In the declared realization, the characteristic polynomial of
$18A_{\mathrm{co}}$ is
$$
(X-12)^2(X-10)^3(X-6)^3.
$$

**Proof.** Let $N_Q$ and $N_H$ be the sums of the 12 quarter-turn and six
half-turn matrices in the corner-orientation core. The exact eigenbasis
identities are
$$
(2N_Q)B=B\operatorname{diag}(d_Q),\qquad
(2N_H)B=B\operatorname{diag}(d_H),\qquad BC=32I
$$
over $\mathbb Z[\sqrt{-3}]$. Doubling the sums puts the cube-root entries in
that ring. After embedding in $\mathbb C$, $B$ is invertible. The paired
diagonal entries for $2N_Q,2N_H$ are $(16,4)$ three times, $(12,12)$ twice,
and $(8,4)$ three times. Since
$18A_{\mathrm{co}}=\tfrac12(2N_Q+2N_H)$, its eigenvalues are $10$ three
times, $12$ twice, and $6$ three times, proving the characteristic
polynomial. $\square$

### Proposition 4.2 (Edge-Orientation Spectrum)

\label{prop:eo-spectrum}
In the declared realization, the characteristic polynomial of
$18A_{\mathrm{eo}}$ is
$$
(X-16)^2(X-14)^3(X-10)^7.
$$

**Proof.** For the signed-permutation sums $N_Q,N_H$, the integer
eigenbasis identities are
$$
N_QB=B\operatorname{diag}(d_Q),\qquad
N_HB=B\operatorname{diag}(d_H),\qquad BC=24I
$$
over $\mathbb Z$. The paired diagonal sums are $16$ twice, $14$ three times,
and $10$ seven times. Since $B$ is invertible and
$18A_{\mathrm{eo}}=N_Q+N_H$, these are the eigenvalues with their full
multiplicities. $\square$

**Certificate data.** In the companion's `Certificates` module, `coB`,
`coC` and their `eoB`, `eoC` counterparts give the full matrices above.
The identities are `co_Q_eig`, `co_H_eig`, `co_inv` and their `eo_`
counterparts; `CoreSpectra` exports `coA_charpoly` and `eoA_charpoly`.
The source entry point is given in Section 10.

### Corollary 4.3 (Full-Group Lower Bound)

\label{cor:full-group-lower-bound}
For the uniform 18-move walk on the Rubik group, the second-largest
eigenvalue, ordered by value, satisfies $\lambda_2\ge8/9$.

**Proof.** Proposition 4.2 gives a nonzero vector $v$ in the declared
finite-dimensional representation with $A_\rho v=(8/9)v$. Choose a complex
linear functional $\varphi$ with $\varphi(v)\ne0$, and define the matrix
coefficient $f:G\to\mathbb C$ by
$$
f(g)=\varphi(\rho(g)v).
$$
Such a functional exists because $v\ne0$ and the representation is finite
dimensional. For the right walk operator
$$
(Pf)(g)=\frac1{18}\sum_{s\in S}f(gs),
$$
we have
$$
 (Pf)(g)=\frac1{18}\sum_{s\in S}\varphi(\rho(gs)v)
       =\varphi\!\left(\rho(g)A_\rho v\right)
       =\frac89 f(g).
$$
The eigenfunction is nonzero because $f(e)=\varphi(v)\ne0$. The generator
set is inverse-closed, so $P$ is self-adjoint. Since it generates the group,
the eigenspace at $1$ consists exactly of constants. Indeed, if $Pf=f$, then
$$
\sum_{g\in G}\sum_{s\in S}|f(gs)-f(g)|^2=0,
$$
by expanding the squares and using $Pf=f$ and self-adjointness. Thus $f$ is
constant along every generator edge, and connectedness forces it to be
constant on $G$. The $8/9$ eigenfunction is therefore orthogonal to
constants, and $\lambda_2(P)\ge8/9$. $\square$

For $\operatorname{gap}(P)=1-\lambda_2(P)$, Corollary 4.3 gives
$\operatorname{gap}(P)\le1/9$. The matching inequality
$\lambda_2(P)\le8/9$, equivalently $\operatorname{gap}(P)\ge1/9$, is not
established here.

### Computational Projector Certificate

**Computational Certificate 4.4 (Canonical Projector Residuals).** In the
registered complex128 realization, the six numerical spectral projectors have
maximum idempotence residual $1.09\times10^{-14}$, maximum pairwise
orthogonality residual $4.09\times10^{-15}$, and completeness residual
$1.70\times10^{-14}$ in Frobenius norm. Individual compression traces
$\operatorname{Tr}(P_\lambda\rho(s)P_\lambda)$ can be complex.

These are numerical matrix checks. Rational eigenvalues do not imply
entrywise rational projectors or rational individual compression traces in
the declared basis.

## 5. Generator Traces

This section concerns ordinary traces of the representation blocks. These are
not the compression traces
$\chi_\lambda(s)=\operatorname{Tr}(P_\lambda\rho(s)P_\lambda)$ used below.

$$
\rho(g)=P_{\mathrm{cp}}(g)\oplus P_{\mathrm{ep}}(g)\oplus \Omega_{\mathrm{co}}(g)\oplus \Sigma_{\mathrm{eo}}(g).
$$

**Computational Proposition 5.1 (Ordinary Generator Traces).** For each of the 18 specified face-turn generators $s$, the ordinary block traces

$$
\tau_B(s):=\operatorname{Tr}(\rho_B(s)),\qquad B\in\{\mathrm{cp},\mathrm{ep},\mathrm{co},\mathrm{eo}\},
$$

are integers.

**Proof.**

The permutation-block traces count fixed basis states. The signed edge-orientation block has integer trace. In the corner-orientation block, the $\omega$ and $\omega^2$ contributions occur with balanced multiplicities for each canonical face turn, leaving an integer trace. $\square$

**Computational Corollary 5.2 (Ordinary Face-Triple Trace).** For a canonical face triple $\{g,g^{-1},g_{180}\}$,

$$
\operatorname{Tr}\!\left(\rho(g)+\rho(g^{-1})+\rho(g_{180})\right)\in\mathbb Z.
$$

This corollary concerns the ordinary trace on $V$. It does not imply that $\sum_s\operatorname{Tr}(P_\lambda\rho(s))$ is integral on each eigenspace.

![The three cube roots of unity and the identity $\omega+\omega^2+1=0$.](../../figures/paper1/fig3_phase_cancellation.png)

## 6. Conditional Arithmetic Criteria

### Corollary 6.1 (Trace Rationality Criterion)

Let $S$ be nonempty and finite, and let

$$
A=\frac{1}{|S|}\sum_{s\in S}\rho(s).
$$

For every eigenvalue $\lambda$ of $A$,

$$
\lambda\in\mathbb Q
\quad\Longleftrightarrow\quad
\sum_{s\in S}\chi_\lambda(s)\in\mathbb Q.
$$

**Proof.** Proposition 3.1 gives

$$
\sum_{s\in S}\chi_\lambda(s)=|S|d_\lambda\lambda.
$$

Since $|S|d_\lambda$ is a positive integer, either side is rational exactly
when the other is rational. $\square$

### Proposition 6.2 (Partition-Integrality Certificate)

Fix an eigenvalue $\lambda$ and a predeclared partition
$S=\bigsqcup_{i=1}^k S_i$. If

$$
\sum_{s\in S_i}\chi_\lambda(s)\in\mathbb Z,
\qquad i=1,\ldots,k,
$$

then $\lambda\in\mathbb Q$.

**Proof.** Summing the integer part-sums produces an integer total sum, which is
therefore rational, so
Corollary 6.1 applies. $\square$

The partition-integrality condition is sufficient; its existence is not an
assumption of the canonical census.

**Computational Observation 6.3 (Canonical Face-Partition Sums).** In the
declared canonical realization, individual compression traces can be complex,
and the computed per-face sums are not all integers. In particular, the
symmetric face sums for $V_{8/9}$ and $V_{5/9}$ are $16/3$ and $530/3$,
respectively. Thus, the ordinary generator-trace integrality established in
Computational Proposition 5.1 does not supply the hypothesis required by
Proposition 6.2.

## 7. Finite Generator-Family Contrast

The block-union theorem alone does not determine the arithmetic field of a modified
averaging operator. A finite negative control makes that boundary explicit.

**Computational Observation 7.1 (Broken-Face Comparison).** In the
specified generator family containing eight quarter turns, formed by removing
one spatial axis, the computed spectrum contains

$$
\lambda_\pm=\frac{5\pm\sqrt5}{8}
\approx0.90450850,\;0.34549150.
$$

These values occur in the ep and eo restrictions. Their displayed quadratic
forms are numerical recognitions against the declared matrices, not exact
minimal-polynomial certificates. This comparison does not establish a
necessary or sufficient face-completeness criterion for rationality.

![Numerical spectral contrast between the 18-generator family and the eight-generator broken-face control.](../../figures/paper1/fig4_symmetry_breaking.png)

## 8. Joint-Spectral Refinement

The blockwise census interfaces with a finer joint-spectral construction.
Let
$\mathrm{QT}_{\mathrm{all}}$ be the uniform average of the twelve quarter
turns and $\mathrm{HT}_{\mathrm{all}}$ the uniform average of the six half
turns. Then, exactly by definition,

$$
A_{18}=\frac23\mathrm{QT}_{\mathrm{all}}
      +\frac13\mathrm{HT}_{\mathrm{all}}.
$$

If these two Hermitian averages commute exactly, the images of the primitive
spectral idempotents of their generated commutative algebra form a joint
spectral resolution. The QT/HT joint-sector registration and its conditional
collision-quotient interpretation are studied separately
\cite{paper2,paper4}; neither is used in the proofs here.

## 9. Claim Status and Boundary

The block and trace identities hold under their stated finite-dimensional
hypotheses. The spectra and multiplicities in Proposition 3.5 concern the
specified 228-dimensional representation; Corollary 4.3 is a one-sided
statement about the full 18-move walk. The broken-face quadratic forms and
projector residuals remain numerical observations. In particular, exact
canonical spectra do not supply the partition-integrality hypothesis in
Proposition 6.2.

## 10. Computational Artifacts

The companion contains exact generator tables, eigenbasis certificates,
Lean proofs and finite numerical controls. Source correspondence and
reproduction instructions are organized under `experiments/paper1/` in the
[RIME Lite repository](https://github.com/dooven-prime/rime-lite), with
`FORMALIZATION_MAP.v3.md` as the statement-to-source entry point.

## 11. Conclusion

The canonical average has an exact six-layer spectrum obtained from four
invariant block calculations. Its edge-orientation constituent also
constrains the full walk through a nonzero matrix-coefficient eigenfunction.
The compression-trace identity separates this spectral classification from
its arithmetic explanation: ordinary trace integrality and canonical block
structure do not supply the stronger eigenspace-integrality certificate.

## Appendix A: Canonical Spectral Summary

The exact block spectra give the following layer-by-layer reference.

### A.1 Six Canonical Layers

| $k$ | $\lambda = 1 - k/9$ | Dim | Label | Block composition |
|:---:|:--------------------:|:---:|:-----:|:------------------|
| 0 | 1 | 20 | $V_1$ | cp(8) + ep(12) |
| 1 | 8/9 | 2 | $V_{8/9}$ | eo(2) |
| 2 | 7/9 | 39 | $V_{7/9}$ | ep(36) + eo(3) |
| 3 | 2/3 | 26 | $V_{2/3}$ | ep(24) + co(2) |
| 4 | 5/9 | 106 | $V_{5/9}$ | cp(24) + ep(72) + co(3) + eo(7) |
| 6 | 1/3 | 35 | $V_{1/3}$ | cp(32) + co(3) |

Total: $20+2+39+26+106+35 = 228$. The label $k=5$ ($\lambda=4/9$) is absent from every block spectrum.

### A.2 Block Label Sets

The union formula $\mathcal{K}(A) = \bigcup_B \mathcal{K}_B$ (Theorem~\ref{thm:block-spectral-union}):

| Block | Dim | $k$-set | Derivation / certificate |
|:-----:|:---:|:--------|:-----------------|
| cp | 64 | $\{0,4,6\}$ | $Q_3$ Hamming scheme (Krawtchouk) |
| ep | 144 | $\{0,2,3,4\}$ | Face-incidence adjacency algebra |
| co | 8 | $\{3,4,6\}$ | Doubled eigenbasis certificate over $\mathbb Z[\sqrt{-3}]$ |
| eo | 12 | $\{1,2,4\}$ | Integer eigenbasis certificate |

Union: $\{0,4,6\} \cup \{0,2,3,4\} \cup \{3,4,6\} \cup \{1,2,4\} = \{0,1,2,3,4,6\}$.
