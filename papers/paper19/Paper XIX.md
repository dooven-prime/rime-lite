# Exact Transport Coarse-Graining and Noncommutative Energy

### The Intertwining Gram Defect on the 228-Dimensional Rubik Representation

**WuJun Chen**

Independent Researcher

*RIME Paper XIX, version 1.0. Exact Frobenius-mass aggregation, spectral
commutator energy, and the Gram defect of the six-layer Rubik quotient.*

***

## Abstract

Spectral coarse-graining can preserve transport mass and energy while changing the dynamics of the quotient. For a finite reversible chain $K$, let $J$ lift coarse observables, let $R=J^*$ average over fibers, and let $P=JR$. With $\overline K=RKJ$, the failure to intertwine is
$$E := (I-P)KJ = KJ-J\overline K.$$
The two-step defect is exactly the Gram operator
$$RK^2J-\overline K^2 = E^*E \succeq 0.$$
It vanishes precisely under strong lumpability, and its trace equals $\lVert E\rVert_{\mathrm{HS}}^2$.

The chain is induced by the one-step Frobenius transport weights of the canonical Rubik representation of dimension 228. We compute the exact rational $9\times9$ transport matrix and show that $\alpha=2/3$ is the unique internal collision parameter that hides direct transport mass. The resulting six-layer quotient internalizes directed mass $520$ while preserving commutator energy $1360/27$. The affine energy is $\mathcal T(\alpha)=\frac{1150}{3}\alpha^2-480\alpha+200$, with unique minimizer $72/115$.

For this quotient, the closure-defect trace is $2902418293/25378584660$. The residual has rank $3=9-6$, filling the entire hidden subspace.

**Keywords:** spectral coarse-graining; intertwining defect; Gram operator; orthogonal projectors; commutator energy; reversible Markov chain; strong lumpability; Rubik cubie representation.

---

## Notation {.unnumbered}

| Symbol | Meaning |
|---|---|
| $V = \mathbb{C}^{228}$ | 228-dimensional Rubik cubie representation space, decomposing into blocks $\mathrm{cp}\oplus\mathrm{ep}\oplus\mathrm{co}\oplus\mathrm{eo}$ |
| $S$ | Canonical 18-element face-turn generating set ($12$ quarter turns and $6$ half turns); $\rho(g)$ unitary |
| $QT, HT$ | Uniform averages over the $12$ quarter turns and $6$ half turns; $QT\cdot HT = HT\cdot QT$ |
| $A(\alpha)$ | Affine spectral interpolation $\alpha\,QT + (1-\alpha)\,HT$; $A(2/3)$ is the canonical 18-turn average |
| $S_1,\dots,S_9$, $Q_i$ | Nine exact $(QT,HT)$ joint-spectral sectors and their orthogonal projectors; $d_i = \dim S_i$ |
| $W_{ij}$ | Exact one-step transport mass $\sum_{g\in S}\lVert Q_j\rho(g)Q_i\rVert_F^2 \in \mathbb{Q}_{\ge 0}$ |
| $\mathcal{T}(\alpha)$ | Total spectral commutator energy $\sum_{g\in S}\lVert[A(\alpha),\rho(g)]\rVert_F^2$ |
| $L_1,\dots,L_6$, $P_C$ | Six canonical eigenspace layers of $A(2/3)$ and their coarse projectors $P_C = \sum_{i\in C} Q_i$ |
| $W^{(6)}_{CD}$ | Coarse $6\times 6$ transport matrix $\sum_{g\in S}\lVert P_D\rho(g)P_C\rVert_F^2 = \sum_{i\in C,\,j\in D} W_{ij}$ |
| $K, \pi, \overline{K}$ | Scalar transport Markov kernel $K_{ij}=W_{ij}/(18d_i)$, stationary distribution $\pi_i=d_i/228$, coarse kernel $\overline{K}=RKJ$ |
| $J, R, P$ | Lift $J$, $\pi$-conditional expectation $R=J^*$, and orthogonal projection $P=JR$ onto layer-constant functions |
| $E, D$ | Intertwining residual $E=(I-P)KJ=KJ-J\overline K$ and two-step Gram defect $D=RK^2J-\overline K^2=E^*E$ |
| $\mathcal{D}_K(f)$ | Reversible Markov Dirichlet energy $\frac{1}{2}\sum_{i,j}\pi_i K_{ij}(f_i-f_j)^2$ |
| $\mathcal{L}(P,K)$ | Two-step Hilbert–Schmidt dynamical closure defect $\lVert E\rVert_{\mathrm{HS}}^2 = \operatorname{tr}(D)$ |

---

## 1. Problem, Motivation, and Main Theorems

### 1.1 The Central Question and the Intertwining Defect

Spectral decomposition is a standard tool for organizing transport in finite-dimensional unitary representations, yet spectral partitions need not be invariant under the generating operators. When an operator $A$ has degenerate eigenvalues—a *spectral collision*—its eigenspace decomposition merges distinct joint-spectral sectors of a finer commuting algebra into coarser layers. This raises a basic structural question:

> **What transport information does spectral coarse-graining preserve exactly, and what information must it lose?**

The nine joint-spectral sectors, their direct-transport graph, and the collision geometry of the affine family $A(\alpha)=\alpha QT+(1-\alpha)HT$ are recalled in Section 1.2. These structures are connected here through the exact scalar weights
$$W_{ij}=\sum_{g\in S}\lVert Q_j\rho(g)Q_i\rVert_F^2.$$
They aggregate additively under orthogonal projector sums and determine the commutator energy. After normalization, they also define a reversible chain whose coarse dynamics may fail to intertwine with the fine chain. For a coarse partition, set $\overline K=RKJ$ and $E=(I-P)KJ$. Then the two-step defect is
$$D:=RK^2J-\overline K^2=E^*E\succeq0.$$
The Gram operator of this residual is the exact compression defect.

Table 1.1 summarizes these properties on the canonical six-layer eigenspace quotient of the uniform 18-turn Rubik average $A(2/3)$.

**Table 1.1: Exact aggregation, energy, and dynamical closure at $\alpha=2/3$.**

| Observable | Status at $\alpha=2/3$ | Exact value |
|---|---|---|
| One-step Frobenius total mass | **Preserved exactly** | $\sum_{C,D} W^{(6)}_{CD} = \sum_{i,j} W_{ij} = 4104$ |
| Spectral commutator / Dirichlet energy at $\alpha=2/3$ | **Preserved exactly** | $\mathcal{T}_{\mathrm{fine}}(2/3) = \mathcal{T}_{\mathrm{coarse}}(2/3) = 1360/27$ |
| Fine cross-sector transport structure | **Internalized within collision classes** | $3$ of $10$ edges move to coarse diagonal retention; $520/(5128/3) = 195/641 \approx 30.4212\%$ of fine cross-sector mass |
| Two-step scalar Markov dynamics | **Gram defect of failed intertwining** | $D=E^*E$; $\mathcal{L}(P,K)=2902418293/25378584660$; $\operatorname{rank}E=3=9-6$ |

### 1.2 Related work

Finite-group representations supply the ambient language for the cubie representation \cite{serre1977,joyner2008}. Random-walk averages on finite groups give the averaging-operator viewpoint \cite{diaconis1988}. Association schemes describe commuting adjacency algebras and their primitive idempotents \cite{bannaiIto1984,godsil1993}; their quotients require additional equitable-partition structure \cite{godsilMartin1995quotients}. The six-layer quotient used here is the eigenspace partition of a spectral collision, and it need not be equitable.

A function of a Markov process is itself Markovian under an intertwining relation between the fine and coarse kernels \cite{rogersPitman1981}. For a finite chain, strong lumpability is the corresponding exact quotient condition: the aggregated transition probabilities are independent of the fine state inside each class \cite{kemenySnell1976,burkeRosenblatt1958}.

The exact block spectra of the 228-dimensional representation are given in \cite{paper1}. The nine joint-spectral sectors and their direct-transport graph are constructed in \cite{paper2}, and the affine collision geometry of those sectors is classified in \cite{paper4}. Image--kernel obstructions for matrix-valued projected compositions are studied in \cite{paper3}. The present paper aggregates the same sector data into Frobenius weights, a commutator energy, and a reversible scalar chain.

### 1.3 Organization

Section 2 proves the projector aggregation and commutator-energy identities. Sections 3–6 compute the exact Rubik transport weights, classify collision quotients, and compare mass with energy. Figure 1 records the three internalized transport edges of the six-layer quotient and the intertwining residual. Section 7 develops the general Gram-defect theorem and evaluates its trace and rank for the canonical six-layer quotient. Section 8 records the model boundary and further questions. Appendices A–E contain the transport matrices, collision census, edgewise derivative data, coarse matrix, and layerwise two-step defects.

---

## 2. General Orthogonal-Projector Transport and Commutator Energy

Let $\mathcal{H} = \mathbb{C}^n$ with standard inner product, and let $\lVert M\rVert_F^2 = \sum_{a,b} |M_{ab}|^2 = \operatorname{Re}\operatorname{tr}(M^* M)$ denote the squared Frobenius norm on $M_n(\mathbb{C})$.

**Definition 2.1 (Complete orthogonal projector family).** A finite family $\{Q_i\}_{i\in I}$ in $M_n(\mathbb{C})$ is a *complete orthogonal projector family* if:

1. $Q_i^* = Q_i$ (Hermitian),
2. $Q_i Q_j = \delta_{ij} Q_i$ (idempotent and pairwise orthogonal), and
3. $\sum_{i\in I} Q_i = I_n$ (resolution of the identity).

Given a subset $C \subseteq I$, define the coarse projector $P_C := \sum_{i\in C} Q_i$.

### 2.1 Coarse-Graining Mass Additivity

**Theorem 2.2 (Frobenius-squared coarse-graining identity).** *For any matrix $U \in M_n(\mathbb{C})$ and subsets $C, D \subseteq I$,*
$$\lVert P_D U P_C\rVert_F^2 = \sum_{i\in C}\sum_{j\in D} \lVert Q_j U Q_i\rVert_F^2.$$

**Proof.** Expand $P_D U P_C = \sum_{i\in C,\,j\in D} Q_j U Q_i$. For any $(i,j), (i',j') \in C\times D$, cyclicity of the trace and orthogonality of $\{Q_k\}$ give
$$\operatorname{tr}\big((Q_j U Q_i)^*(Q_{j'} U Q_{i'})\big) = \operatorname{tr}\big(Q_i U^* Q_j Q_{j'} U Q_{i'}\big) = \delta_{jj'}\operatorname{tr}\big(Q_{i'} Q_i U^* Q_j U\big),$$
and the last step is
$$\delta_{ii'}\delta_{jj'}\operatorname{tr}\big((Q_j U Q_i)^*(Q_j U Q_i)\big).$$
Taking real parts, the summands $Q_j U Q_i$ are pairwise Frobenius-orthogonal. The Pythagorean identity then gives the stated sum. $\square$

In particular, summing over any finite set of operators $U \in S$ immediately yields the mass-layer aggregation law $W_{CD} = \sum_{i\in C}\sum_{j\in D} W_{ij}$.

### 2.2 Unitary Sector Leakage

**Theorem 2.3 (Unitary sector leakage identity).** *If $U \in M_n(\mathbb{C})$ is unitary ($U^*U = UU^* = I_n$), then for every $i \in I$,*
$$\frac{1}{2}\lVert[U, Q_i]\rVert_F^2 = \sum_{j \ne i} \lVert Q_j U Q_i\rVert_F^2.$$

**Proof.** Write $Q_i^\perp = I_n - Q_i = \sum_{j\ne i} Q_j$. Expanding $[U, Q_i] = U Q_i - Q_i U$ and decomposing on the left and right by $Q_i + Q_i^\perp = I_n$ gives $[U, Q_i] = Q_i^\perp U Q_i - Q_i U Q_i^\perp$, whose two terms are Frobenius-orthogonal. Hence
$$\lVert[U, Q_i]\rVert_F^2 = \lVert Q_i^\perp U Q_i\rVert_F^2 + \lVert Q_i U Q_i^\perp\rVert_F^2.$$
By unitarity of $U$, $\lVert U Q_i\rVert_F^2 = \operatorname{tr}(Q_i U^* U Q_i) = \operatorname{tr}(Q_i) = \lVert Q_i U\rVert_F^2$. Subtracting $\lVert Q_i U Q_i\rVert_F^2$ from both sides via Theorem 2.2 shows $\lVert Q_i^\perp U Q_i\rVert_F^2 = \lVert Q_i U Q_i^\perp\rVert_F^2$, so $\frac{1}{2}\lVert[U, Q_i]\rVert_F^2 = \lVert Q_i^\perp U Q_i\rVert_F^2 = \sum_{j\ne i}\lVert Q_j U Q_i\rVert_F^2$. $\square$

### 2.3 Spectral Commutator Energy Identity

**Theorem 2.4 (Spectral commutator energy).** *Let $A = \sum_{i\in I} \lambda_i Q_i$ with $\lambda_i \in \mathbb{R}$, and let $U \in M_n(\mathbb{C})$ be arbitrary. Then for every $i, j \in I$,*
$$Q_j [A, U] Q_i = (\lambda_j - \lambda_i)\,Q_j U Q_i,$$
*and consequently*
$$\lVert[A, U]\rVert_F^2 = \sum_{i,j\in I} (\lambda_i - \lambda_j)^2 \lVert Q_j U Q_i\rVert_F^2.$$

**Proof.** By orthogonality, $Q_j A = \lambda_j Q_j$ and $A Q_i = \lambda_i Q_i$, whence
$$Q_j [A, U] Q_i = Q_j A U Q_i - Q_j U A Q_i = (\lambda_j - \lambda_i)\,Q_j U Q_i.$$
Applying Theorem 2.2 with $C = D = I$ (so $P_C = P_D = I_n$) to the matrix $[A, U]$ yields
$$\lVert[A, U]\rVert_F^2 = \sum_{i,j\in I} \lVert Q_j [A, U] Q_i\rVert_F^2 = \sum_{i,j\in I} (\lambda_j - \lambda_i)^2 \lVert Q_j U Q_i\rVert_F^2 = \sum_{i,j\in I} (\lambda_i - \lambda_j)^2 \lVert Q_j U Q_i\rVert_F^2.$$
$\square$

### 2.4 Quadratic Affine Energy and Unique Minimizer

Now consider two commuting spectral operators $A_1 = \sum_{i\in I} q_i Q_i$ and $A_0 = \sum_{i\in I} h_i Q_i$ ($q_i, h_i \in \mathbb{R}$) and their affine interpolation $A(\alpha) = \alpha A_1 + (1-\alpha) A_0 = \sum_{i\in I} \lambda_i(\alpha) Q_i$, where $\lambda_i(\alpha) = \alpha q_i + (1-\alpha) h_i = h_i + \alpha(q_i - h_i)$. For a finite family of operators $S$ with transport weights $W_{ij} = \sum_{g\in S}\lVert Q_j U_g Q_i\rVert_F^2 \ge 0$, define the total noncommutative energy
$$\mathcal{T}(\alpha) := \sum_{g\in S} \lVert[A(\alpha), U_g]\rVert_F^2 = \sum_{i,j\in I} W_{ij}\big(\lambda_i(\alpha) - \lambda_j(\alpha)\big)^2.$$

**Theorem 2.5 (Quadratic form and unique global minimizer).** *Write $\Delta_{ij}^q = q_i - q_j$, $\Delta_{ij}^h = h_i - h_j$, and $\delta_{ij} = \Delta_{ij}^q - \Delta_{ij}^h$. Then $\mathcal{T}(\alpha) = c_2 \alpha^2 + c_1 \alpha + c_0$ with*
$$c_2 = \sum_{i,j} W_{ij}\delta_{ij}^2 \ge 0, \qquad c_1 = 2\sum_{i,j} W_{ij}\Delta_{ij}^h \delta_{ij}, \qquad c_0 = \sum_{i,j} W_{ij}(\Delta_{ij}^h)^2.$$
*Whenever $c_2 > 0$, $\mathcal{T}$ attains its unique global minimum on $\mathbb{R}$ at $\alpha_{\min} = -c_1/(2c_2)$, with*
$$\mathcal{T}(\alpha) - \mathcal{T}(\alpha_{\min}) = c_2(\alpha - \alpha_{\min})^2 \qquad (\forall \alpha \in \mathbb{R}).$$

**Proof.** Substituting $\lambda_i(\alpha) - \lambda_j(\alpha) = \Delta_{ij}^h + \alpha\delta_{ij}$ and expanding the square gives $\mathcal{T}(\alpha) = c_2\alpha^2 + c_1\alpha + c_0$ with $c_2 \ge 0$ since $W_{ij} \ge 0$. Completing the square for $c_2 > 0$ yields $\mathcal{T}(\alpha) = c_2(\alpha + c_1/(2c_2))^2 + (c_0 - c_1^2/(4c_2))$, establishing uniqueness and the exact excess formula. $\square$

---

## 3. The One-Step Frobenius Transport Weights

### 3.1 The Nine Joint-Spectral Sectors

On the 228-dimensional Rubik cubie representation $V = V_{\mathrm{cp}} \oplus V_{\mathrm{ep}} \oplus V_{\mathrm{co}} \oplus V_{\mathrm{eo}}$, the nine joint eigenspaces $S_1,\dots,S_9$ of $(QT, HT)$ \cite{paper1,paper2} have dimensions summing to $\sum_{i=1}^9 d_i = 20 + 2 + 39 + 26 + 1 + 39 + 66 + 8 + 27 = 228$. Their exact $(q_i, h_i)$ eigenvalues, dimensions, and physical supports are listed in Table 3.1. The affine branches $\lambda_i(\alpha) = \alpha q_i + (1-\alpha) h_i$ and the canonical layers at $\alpha=2/3$ are listed in Table 3.2.

**Table 3.1: Joint-spectral sectors.**

| Sector | $q_i$ ($QT$) | $h_i$ ($HT$) | $d_i$ | Physical support |
|---|---:|---:|---:|---|
| $S_1$ | $1$ | $1$ | $20$ | $\mathrm{cp}, \mathrm{ep}$ |
| $S_2$ | $5/6$ | $1$ | $2$ | $\mathrm{eo}$ |
| $S_3$ | $5/6$ | $2/3$ | $39$ | $\mathrm{ep}, \mathrm{eo}$ |
| $S_4$ | $1/2$ | $1$ | $26$ | $\mathrm{ep}, \mathrm{co}$ |
| $S_5$ | $1/3$ | $1$ | $1$ | $\mathrm{eo}$ |
| $S_6$ | $1/2$ | $2/3$ | $39$ | $\mathrm{ep}, \mathrm{eo}$ |
| $S_7$ | $2/3$ | $1/3$ | $66$ | all four blocks |
| $S_8$ | $0$ | $1$ | $8$ | $\mathrm{cp}$ |
| $S_9$ | $1/3$ | $1/3$ | $27$ | $\mathrm{cp}, \mathrm{co}$ |

**Table 3.2: Affine branches and canonical layers.**

| Sector | $\lambda_i(\alpha)$ | $\lambda_i(2/3)$ | Layer at $\alpha=2/3$ |
|---|---|---:|---|
| $S_1$ | $1$ | $1$ | $L_1$ |
| $S_2$ | $1 - \frac{1}{6}\alpha$ | $8/9$ | $L_2$ |
| $S_3$ | $\frac{2}{3} + \frac{1}{6}\alpha$ | $7/9$ | $L_3$ |
| $S_4$ | $1 - \frac{1}{2}\alpha$ | $2/3$ | $L_4$ |
| $S_5$ | $1 - \frac{2}{3}\alpha$ | $5/9$ | $L_5$ |
| $S_6$ | $\frac{2}{3} - \frac{1}{6}\alpha$ | $5/9$ | $L_5$ |
| $S_7$ | $\frac{1}{3} + \frac{1}{3}\alpha$ | $5/9$ | $L_5$ |
| $S_8$ | $1 - \alpha$ | $1/3$ | $L_6$ |
| $S_9$ | $\frac{1}{3}$ | $1/3$ | $L_6$ |

### 3.2 Exact $9\times 9$ Rational Transport Matrix

For the 18 canonical face turns $S = \{g_1,\dots,g_{18}\}$ acting unitarily by $\rho(g)$, define
$$W_{ij} := \sum_{g\in S} \lVert Q_j \rho(g) Q_i\rVert_F^2 \qquad (1 \le i,j \le 9).$$

**Theorem 3.1 (Exact Rubik transport weights).** *Every entry of $W$ is an exact nonnegative rational number with $3 W_{ij} \in \mathbb{Z}_{\ge 0}$, listed in Appendix A, Table A.1. Moreover:*

1. *(Symmetry)* $W_{ij} = W_{ji}$ for all $i,j$.
2. *(Row-sum conservation)* $\sum_{j=1}^9 W_{ij} = 18 d_i$ for every $i$, and $\sum_{i,j=1}^9 W_{ij} = 18 \cdot 228 = 4104$.
3. *(Exact support equivalence)* For $i \ne j$, $W_{ij} \ne 0$ if and only if $\{S_i,S_j\}$ is an edge of the ten-edge direct transport graph of \cite{paper2}.

Summing all off-diagonal entries gives the fine cross-sector transport mass
$$\sum_{i\ne j} W_{ij} = \frac{5128}{3}, \qquad \sum_{i=1}^9 W_{ii} = \frac{7184}{3}, \qquad \frac{5128}{3} + \frac{7184}{3} = 4104.$$

### 3.3 Four-Block Decomposition

Because each $\rho(g)$ and each $Q_i$ is block-diagonal across the four physical cubie blocks $\mathrm{cp}, \mathrm{ep}, \mathrm{co}, \mathrm{eo}$, the squared Frobenius norm splits additively:
$$W_{ij} = W^{\mathrm{cp}}_{ij} + W^{\mathrm{ep}}_{ij} + W^{\mathrm{co}}_{ij} + W^{\mathrm{eo}}_{ij}.$$
The corner-orientation block involves cube roots of unity, so its projector entries lie in $\mathbb Q(\sqrt{-3})$; the other three blocks are rational. The resulting exact blockwise decomposition is listed in Appendix A, Table A.2, and sums to $W_{ij}$ in each entry.

---

## 4. Spectral Collisions and the Quotient Partition

The exact matrix $W$ determines which spectral collisions internalize positive one-step transport mass. For the affine family $A(\alpha) = \alpha\,QT + (1-\alpha)\,HT$, an unordered direct transport edge $\{S_i, S_j\}$ ($i < j$, $W_{ij} > 0$) is *hidden* at parameter $\alpha \in \mathbb{R}$ when its endpoint eigenvalues collide, $\lambda_i(\alpha) = \lambda_j(\alpha)$. The resulting coarse class absorbs that edge into diagonal retention. The full real-line census records every edge–parameter incidence, while the interval $(0,1)$ identifies the quotient used in the dynamical theorem.

### 4.1 Complete Edge–Parameter Collision Census

Solving $\lambda_i(\alpha) = \lambda_j(\alpha)$ for each of the ten direct edges separates the number of **edge–parameter collision incidences** from the number of **distinct real collision parameters**:

- **Nine** of the ten direct edges each collide at a unique real parameter $\alpha^*$.
- The tenth edge, $S_2\text{--}S_6$, has parallel affine branches:
  $$\lambda_2(\alpha) - \lambda_6(\alpha) = \Big(1 - \frac{1}{6}\alpha\Big) - \Big(\frac{2}{3} - \frac{1}{6}\alpha\Big) \equiv \frac{1}{3} \ne 0,$$
  so $S_2\text{--}S_6$ is **never** hidden at any $\alpha \in \mathbb{R}$.
- The nine edge–parameter collision incidences fall onto only **five distinct real parameters**: $\{0, 2/3, 1, 4/3, 2\}$.

**Theorem 4.1 (Full real-line collision classification).** *For $1 \le i < j \le 9$ and $\alpha \in \mathbb{R}$, the direct edge $\{S_i,S_j\}$ is hidden at $\alpha$ if and only if $(i, j, \alpha)$ belongs to one of the nine incidences in Appendix B, Table B.1.*

### 4.2 The Unique Internal Edge-Hiding Collision Theorem

On the closed interpolation interval $[0,1]$, the affine family has seven distinct spectral collision points among all $\binom{9}{2}=36$ sector pairs: the endpoints $0, 1$ and five internal points $2/7, 2/5, 1/2, 2/3, 4/5$ \cite{paper4}. Intersecting this collision census with the exact direct transport graph isolates $\alpha = 2/3$ uniquely.

**Theorem 4.2 (Unique internal edge-hiding collision).** *For $\alpha \in (0, 1)$, there exists a direct transport edge $(i,j)$ hidden by $A(\alpha)$ if and only if $\alpha = 2/3$. At the four remaining internal spectral collisions $\alpha \in \{2/7, 2/5, 1/2, 4/5\}$, every colliding pair is a non-edge ($W_{ij}=0$) and zero transport mass is hidden.*

The complete interval census of all seven collision points is given in Appendix B, Table B.2.

---

## 5. The Energy Functional on the Same Weight Matrix

### 5.1 Closed-Form Energy Polynomial and Minimizer Separation

The collision parameter determines which edges become internal to a coarse class. The energy uses the same weights $W_{ij}$ and the affine spectral coordinates to measure the total commutator size. Applying Theorems 2.4 and 2.5 gives a closed-form quadratic polynomial for $\mathcal{T}(\alpha) = \sum_{g\in S} \lVert[A(\alpha), \rho(g)]\rVert_F^2$.

**Theorem 5.1 (Exact energy and minimizer separation).** *For every $\alpha \in \mathbb{R}$,*
$$\mathcal{T}(\alpha) = \frac{1150}{3}\alpha^2 - 480\alpha + 200.$$
*Its unique global minimizer on $\mathbb{R}$ is*
$$\alpha_{\min} = \frac{72}{115} \approx 0.626087 \ne \frac{2}{3},$$
*with minimum energy*
$$\mathcal{T}\!\left(\frac{72}{115}\right) = \frac{1144}{23} \approx 49.739130 < \frac{1360}{27} \approx 50.370370 = \mathcal{T}\!\left(\frac{2}{3}\right).$$
*The exact canonical excess above the global minimum is*
$$\mathcal{T}\!\left(\frac{2}{3}\right) - \mathcal{T}\!\left(\frac{72}{115}\right) = \frac{392}{621} \approx 0.631240 \quad (+1.2691\%).$$

The three edges internalized at $\alpha=2/3$ contribute nothing to $\mathcal{T}'(2/3)$. The remaining edge weights determine the location of the global energy minimizer.

### 5.2 Edgewise Derivative Accounting

Writing $\mathcal{T}(\alpha) = \sum_{\{i,j\}\in E} \mathcal{T}_{ij}(\alpha)$, with $\mathcal{T}_{ij}(\alpha) = 2 W_{ij}(\lambda_i(\alpha) - \lambda_j(\alpha))^2$, decomposes the derivative at the canonical collision parameter by edges.

**Theorem 5.2 (Edge-by-edge derivative competition).** *At $\alpha = 2/3$, the ten edge derivatives $\mathcal{T}'_{ij}(2/3) = 4 W_{ij}(\lambda_i(2/3)-\lambda_j(2/3))(\lambda'_i - \lambda'_j)$ take the exact values listed in Appendix C, Table C.1. In particular:*

1. *(Exact cancellation)* $\mathcal{T}'_{36}(2/3) + \mathcal{T}'_{37}(2/3) = \frac{208}{9} - \frac{208}{9} = 0$.
2. *(Positive vs. negative competition)* Positive contributions sum to $\frac{16}{9} + \frac{208}{9} + \frac{176}{3} = \frac{752}{9}$; negative contributions sum to $-\frac{208}{9} - \frac{64}{3} - 8 = -\frac{472}{9}$.
3. *(Net derivative)* $\mathcal{T}'(2/3) = \frac{752}{9} - \frac{472}{9} = \frac{280}{9} > 0$.

---

## 6. The Canonical Collision Quotient: Mass and Energy

### 6.1 Exact $6\times 6$ Coarse Transport Matrix at $\alpha = 2/3$

At $\alpha = 2/3$, the nine joint sectors collapse onto the six canonical eigenspace layers of $A(2/3)$. This fixes the partition used below to construct $J$, $R$, and the intertwining residual:
$$L_1 = \{S_1\},\quad L_2 = \{S_2\},\quad L_3 = \{S_3\},\quad L_4 = \{S_4\},\quad L_5 = \{S_5, S_6, S_7\},\quad L_6 = \{S_8, S_9\},$$
with eigenvalues $(1, 8/9, 7/9, 2/3, 5/9, 1/3)$ and dimensions $d_C = (20, 2, 39, 26, 106, 35)$. Let $P_C = \sum_{i\in C} Q_i$ be the corresponding coarse projectors and $W^{(6)}_{CD} := \sum_{g\in S}\lVert P_D \rho(g) P_C\rVert_F^2$.

**Theorem 6.1 (Exact six-layer transport matrix).** *By Theorem 2.2, $W^{(6)}_{CD} = \sum_{i\in C,\,j\in D} W_{ij}$ takes the exact rational values listed in Appendix D, Table D.1, with row sums $\sum_D W^{(6)}_{CD} = 18 d_C$ and total mass $4104$. The ten fine direct edges reduce to **five** coarse inter-layer edges ($L_2\text{--}L_5, L_3\text{--}L_5, L_4\text{--}L_5, L_4\text{--}L_6, L_5\text{--}L_6$), while the three hidden edges $S_5\text{--}S_6, S_6\text{--}S_7, S_8\text{--}S_9$ are absorbed into the diagonal entries $W^{(6)}_{55}$ and $W^{(6)}_{66}$.*

The diagonal absorption is
$$W^{(6)}_{55} = \big(W_{55} + W_{66} + W_{77}\big) + 2(W_{56} + W_{67}) = \frac{2992}{3} + 2(8 + 156) = \frac{2992}{3} + 328 = \frac{3976}{3},$$
$$W^{(6)}_{66} = \big(W_{88} + W_{99}\big) + 2 W_{89} = 228 + 2(96) = 420.$$
Thus the total directed mass shifted from off-diagonal cross-sector channels into diagonal intra-layer retention is $328 + 192 = 520$.

### 6.2 Two Dimensionless Ratios: Hidden Cross-Sector Mass vs. Total Internalization

To quantify how much transport structure is concealed by the canonical six-layer quotient, we distinguish two exact dimensionless ratios:

1. **Hidden cross-sector transport mass ratio:**
   $$\frac{2(W_{56} + W_{67} + W_{89})}{\sum_{i\ne j} W_{ij}} = \frac{520}{5128/3} = \frac{195}{641} \approx 30.4212\%.$$
2. **Total-mass internalization ratio:**
   $$\frac{2(W_{56} + W_{67} + W_{89})}{\sum_{i,j} W_{ij}} = \frac{520}{4104} = \frac{65}{513} \approx 12.6706\%.$$

The ratio $195/641 \approx 30.4212\%$ is the fraction of fine cross-sector transport that ceases to appear as inter-layer transport after the nine joint sectors collapse to six layers. Total Frobenius mass remains $4104$. The internalized mass is reclassified as diagonal retention.

![Exact spectral aggregation and failed dynamical intertwining. (a) At the canonical weight $\alpha=2/3$, three fine transport edges become intra-layer contributions without loss of total Frobenius mass. (b) The residual $E=(I-P)KJ$ couples coarse observables to the hidden subspace, producing the two-step Gram defect $E^*E$. In the Rubik instance this coupling has maximal rank three.](../../figures/paper19/fig1_spectral_aggregation_gram_defect.png){width=96%}

---

## 7. The Intertwining Residual and Its Gram Defect

The preceding sections determine the fine weights and the collision quotient. Figure 1 records the internalized transport edges of that quotient and the residual that measures dynamical closure. We now normalize those same weights to a reversible Markov chain and ask whether its action intertwines with the coarse chain. The following subsections instantiate the chain, exhibit its failure of lumpability, prove the general Gram identity, and show that the Rubik residual fills the entire hidden subspace.

### 7.1 The Normalized Reversible Transport Markov Chain

Using only symmetry ($W_{ij} = W_{ji}$), nonnegativity ($W_{ij} \ge 0$), and row-sum conservation ($\sum_j W_{ij} = 18 d_i$), define on the nine-state space $\{1,\dots,9\}$ the normalized transition kernel and stationary distribution:
$$K_{ij} := \frac{W_{ij}}{18 d_i}, \qquad \pi_i := \frac{d_i}{228}.$$

**Proposition 7.1 (Stochasticity and detailed balance).** *$K$ is a row-stochastic matrix ($K_{ij}\ge 0$, $\sum_j K_{ij} = 1$) that is reversible with respect to the strictly positive probability distribution $\pi$:*
$$\pi_i K_{ij} = \frac{W_{ij}}{4104} = \pi_j K_{ji} \qquad (1 \le i,j \le 9).$$

**Sector-label chain.** If the initial sector $S_i$ is represented by the maximally mixed state $\sigma_i=Q_i/d_i$, then a uniformly chosen face turn gives the one-step sector probability
$$
\frac{1}{18}\sum_{g\in S}\operatorname{tr}\!\left(Q_j\rho(g)\sigma_i\rho(g)^*\right)=\frac{W_{ij}}{18d_i}=K_{ij}.
$$
Thus $K$ is a Markov model on sector labels. Interpreting $K^m$ as repeated transport in this model reinitializes the state uniformly within the reached sector after each step, replacing it by $Q_j/d_j$. Conditional projection alone does not perform this reinitialization; the projected state can retain within-sector information. Matrix-valued group-word products preserve generator-level directions and phase cancellations \cite{paper3,paper20}.

For example, the exact weights give $K_{26}=1/9$ and $K_{64}=8/39$. These are the only nonzero factors in the sum $(K^2)_{24}=\sum_k K_{2k}K_{k4}$, so $(K^2)_{24}=8/351>0$. Yet $S_2$ and $S_4$ have disjoint physical-block supports. The products $Q_4\rho(g_2)Q_k\rho(g_1)Q_2$ vanish for every intermediate sector $k$ and every generator pair \cite{paper3}, and the vanishing persists at every finite depth \cite{paper20}. The scalar two-step probability therefore does not witness a nonzero matrix-valued route.

### 7.2 Dirichlet Energy Equivalence and Collision Energy Fidelity

For any reversible Markov chain $(K,\pi)$ and real-valued observable $f$, define the Dirichlet energy
$$\mathcal{D}_K(f) := \frac{1}{2}\sum_{i,j} \pi_i K_{ij}(f_i - f_j)^2.$$

**Theorem 7.2 (Commutator–Dirichlet equivalence and collision invariance).**

1. *For the Rubik transport chain $K$ and every $\alpha \in \mathbb{R}$,*
   $$\mathcal{T}(\alpha) = 8208\,\mathcal{D}_K(\lambda(\alpha)).$$
2. *(General collision energy invariance)* *Let $\varphi: I \to \bar{I}$ be any surjection with coarse weights $\overline{W}_{CD} = \sum_{i\in \varphi^{-1}(C),\,j\in\varphi^{-1}(D)} W_{ij}$. If $f_i = \bar{f}_{\varphi(i)}$ is constant on every fiber of $\varphi$, then*
   $$\sum_{i,j\in I} W_{ij}(f_i - f_j)^2 = \sum_{C,D\in\bar{I}} \overline{W}_{CD}(\bar{f}_C - \bar{f}_D)^2.$$
3. *In particular, at $\alpha = 2/3$, although $195/641 \approx 30.4212\%$ of fine cross-sector transport mass is internalized, the six-layer coarse matrix $W^{(6)}$ recovers the commutator energy without error:*
   $$\mathcal{T}_{\mathrm{fine}}\!\left(\frac{2}{3}\right) = \mathcal{T}_{\mathrm{coarse}}\!\left(\frac{2}{3}\right) = \frac{1360}{27}.$$

**Proof.** Substituting $\pi_i K_{ij} = W_{ij}/4104$ gives $\mathcal{D}_K(f) = \frac{1}{8208}\sum_{i,j} W_{ij}(f_i-f_j)^2$, yielding (1). For (2), grouping the double sum over fibers of $\varphi$ shows every intra-fiber term ($C=D$) has $f_i - f_j = 0$, while inter-fiber terms factor $(\bar{f}_C - \bar{f}_D)^2$ out of $\sum_{i\in C,\,j\in D} W_{ij} = \overline{W}_{CD}$. At $\alpha=2/3$, $\lambda_i(2/3)$ is constant on each of the six layers $L_1,\dots,L_6$, yielding (3). $\square$

Thus the affine optimization problem of Section 5 is also the minimization of the Dirichlet energy of an affine spectral coordinate on the reversible Rubik transport chain $K$.

For the collision quotient, this energy identity applies to the lifted coarse observable because $\lambda(2/3)$ is constant on every fiber. Dynamical closure asks whether applying $K$ to any lifted coarse observable leaves it in the coarse subspace, which is the vanishing of the residual defined below.

### 7.3 Failure of Strong Lumpability and Exact Two-Step Return Mismatch

Let $\overline{K}_{CD} := W^{(6)}_{CD}/(18 d_C)$ be the normalized six-layer coarse Markov kernel. A partition $\{C\}$ is *strongly lumpable* for $K$ if the aggregated transition probability $\sum_{j\in D} K_{ij}$ is independent of the choice of fine state $i \in C$ for all $C,D$ \cite{kemenySnell1976,burkeRosenblatt1958}.

**Theorem 7.3 (Failure of strong lumpability).** *The canonical six-layer quotient is **not** a strongly lumpable quotient of $K$. Specifically, from the three fine sectors inside $L_5 = \{S_5, S_6, S_7\}$ into the singleton target layer $L_2 = \{S_2\}$, the exact transition probabilities are pairwise distinct:*
$$K_{5,2} = \frac{8/3}{18} = \frac{4}{27}, \qquad K_{6,2} = \frac{4}{18\cdot 39} = \frac{2}{351}, \qquad K_{7,2} = 0.$$

Because $L_2 = \{S_2\}$ is a singleton layer, starting a two-step walk at $L_2$ involves no ambiguity in the initial intra-layer distribution. Comparing two steps of the fine chain (observed at the six-layer level) against two steps of the coarse chain $\overline{K}$ produces an exact rational discrepancy.

**Theorem 7.4 (Exact two-step return mismatch at $L_2$).** *Starting from $L_2 = \{S_2\}$, the fine and coarse two-step return probabilities satisfy*
$$
(K^2)_{22}=\frac{2134}{3159} > (\overline{K}^2)_{22}=\frac{317}{477},\qquad (K^2)_{22}-(\overline{K}^2)_{22}=\frac{1835}{167427}.
$$

**Proof.** The only positive one-step transitions from $S_2$ are $K_{22}=22/27$, $K_{25}=2/27$, and $K_{26}=1/9$. Detailed balance, or the corresponding entries of $W$, gives $K_{52}=4/27$ and $K_{62}=2/351$. Hence
$$
(K^2)_{22}=(22/27)^2+(2/27)(4/27)+(1/9)(2/351)=2134/3159.
$$
For the coarse chain, $\overline K_{L_2L_2}=22/27$, $\overline K_{L_2L_5}=5/27$, and $\overline K_{L_5L_2}=5/1431$, so
$$
(\overline K^2)_{L_2L_2}=(22/27)^2+(5/27)(5/1431)=317/477.
$$
Subtracting gives the stated discrepancy. It is the $L_2$ diagonal defect in Theorem 7.6. $\square$

### 7.4 The General Two-Step Gram Defect Identity

Let $(I, \pi, K)$ be any finite reversible Markov chain with $\pi_i > 0$, $\sum_i \pi_i = 1$, and $\pi_i K_{ij} = \pi_j K_{ji}$, and let $\varphi: I \to \bar{I}$ be a surjection onto coarse states with coarse measure $\bar{\pi}_C = \sum_{i\in \varphi^{-1}(C)} \pi_i$. Equip $\mathbb{R}^I$ with the inner product $\langle u, v\rangle_\pi = \sum_i \pi_i u_i v_i$ and $\mathbb{R}^{\bar{I}}$ with $\langle \bar{u}, \bar{v}\rangle_{\bar{\pi}} = \sum_C \bar{\pi}_C \bar{u}_C \bar{v}_C$. Define:
- the **lift** $J: \mathbb{R}^{\bar{I}} \to \mathbb{R}^I$, $(J\bar{f})_i = \bar{f}_{\varphi(i)}$;
- the **$\pi$-conditional expectation** $R: \mathbb{R}^I \to \mathbb{R}^{\bar{I}}$, $(Rf)_C = \bar{\pi}_C^{-1}\sum_{i\in\varphi^{-1}(C)} \pi_i f_i$;
- the **orthogonal projection** $P := JR$ onto layer-constant functions; and
- the **coarse-grained kernel** $\overline{K} := RKJ$.

The definitions and reversibility give $RJ = I$, $R = J^*$, $P^2 = P = P^*$, and $K^* = K$.

Write $P^\perp := I-P$ and define the **intertwining residual**
$$E := P^\perp KJ.$$
Since $\overline K=J^*KJ$, this also has the direct form
$$E = KJ-J\overline K.$$
Thus $E$ measures the failure of the intertwining relation $KJ=J\overline K$ \cite{rogersPitman1981}. Relative to the orthogonal decomposition $\mathbb{R}^I=\operatorname{im}J\oplus\ker P$, self-adjointness of $K$ gives the block representation
$$K \sim \begin{pmatrix} \overline K & E^* \\ E & K_{\mathrm h} \end{pmatrix},$$
where $K_{\mathrm h}$ is the compression of $K$ to $\ker P$. Consequently, the coarse-to-coarse block of $K^2$ is $\overline K^2+E^*E$. This block multiplication is the structural source of the two-step identity.

**Theorem 7.5 (Two-step Gram defect and closure characterization).** *For every $\bar{f} \in \mathbb{R}^{\bar{I}}$,*
$$D := RK^2J - \overline{K}^2 = RK(I - P)KJ = E^*E \succeq 0,$$
*meaning $\langle \bar{f}, D\bar{f}\rangle_{\bar{\pi}} = \lVert E\bar{f}\rVert_\pi^2 \ge 0$. Consequently:*

1. *Every diagonal entry satisfies $(RK^2J)_{CC} \ge (\overline{K}^2)_{CC}$ (coarse-graining can never overestimate two-step coarse return probabilities).*
2. *$RK^2J = \overline{K}^2$ if and only if $E = 0$, if and only if the quotient $\varphi$ is strongly lumpable for $K$.*
3. *The Hilbert–Schmidt **dynamical closure defect** satisfies*
   $$\mathcal{L}(P, K) := \lVert E\rVert_{\mathrm{HS}}^2 = \operatorname{tr}(D) \ge 0,$$
   *and vanishes if and only if $\varphi$ is strongly lumpable.*

**Proof.** Since $P=JR$ is an orthogonal projection, $I-P$ is self-adjoint and idempotent. Reversibility gives $K=K^*$, and $R=J^*$. Hence
$$D = RK^2J-RKJRKJ = RK(I-P)KJ = J^*K^*(I-P)^*(I-P)KJ=E^*E.$$
Taking the inner product with $\bar f$ gives $\lVert E\bar f\rVert_\pi^2\ge0$. Setting $\bar f=e_C$, the indicator of a coarse state, yields $\bar\pi_C D_{CC}\ge0$, proving (1). The equality $E=0$ means that $KJ\bar f$ lies in $\operatorname{im}J$ for every $\bar f$. Equivalently, $\sum_{j\in D}K_{ij}$ is constant over each fiber $i\in C$, which is strong lumpability. Finally, summing $\lVert Ee_C\rVert_\pi^2/\bar\pi_C=D_{CC}$ over $C$ gives $\mathcal{L}(P,K)=\operatorname{tr}(D)$. $\square$

### 7.5 Rubik Dynamical Closure Defect

For the six-layer Rubik quotient, the exact matrix $W$ fixes the fine kernel, and the collision partition fixes $J$ and $R$. The resulting residual $E$ therefore gives both a quantitative closure defect through $\operatorname{tr}(E^*E)$ and a structural defect through $\operatorname{rank}E$.

**Theorem 7.6 (Exact Rubik closure defect).** *For the six-layer canonical quotient of the 228-dimensional Rubik transport chain $K$, the two-step defect matrix $D = RK^2J - \overline{K}^2$ has zero row sums, nonnegative diagonal entries, and exact trace*
$$\mathcal{L}(P,K)=\operatorname{tr}(D)=\frac{2902418293}{25378584660}.$$
*The layerwise diagonal entries are listed in Appendix E, Table E.1. Every row sum is zero because $E\mathbf{1}=0$ and $D=E^*E$.*

The layer $L_1=\{S_1\}$ has zero defect because $S_1$ is $G$-invariant ($K_{11}=1$). The remaining five layers have strictly positive two-step return defects. Even the singleton layers $L_2,L_3,L_4$ have positive defects, because a walk that leaves a singleton enters $L_5$ or $L_6$ and returns at rates that depend on the fine subsector visited.

The residual also fills the three-dimensional hidden subspace $\ker P$.

**Corollary 7.7 (Maximal-rank two-step dynamical closure defect).** *Let $E := (I - P)KJ : \mathbb{R}^6 \to \mathbb{R}^9$ and $D := RK^2J - \overline{K}^2 : \mathbb{R}^6 \to \mathbb{R}^6$ for the canonical six-layer Rubik quotient. Then the two-step dynamical closure defect attains the maximal rank permitted by the quotient codimension:*
$\operatorname{rank} D = \operatorname{rank} E = 3 = 9 - 6.$

**Proof.** By the Gram identity of Theorem 7.5, $D = E^*E$ with respect to the positive-definite weighted inner products $(\pi, \bar{\pi})$, so $\ker D = \ker E$ and hence $\operatorname{rank} D = \operatorname{rank} E$. Since $P = JR$ projects the nine-dimensional fine state space onto the six-dimensional lifted coarse subspace $\operatorname{im} J$, we have $\dim \ker P = 9 - 6 = 3$. Because $P(I - P) = 0$, every vector in $\operatorname{im} E$ lies in $\ker P$, giving the upper bound $\operatorname{rank} D = \operatorname{rank} E \le 3$. For the matching lower bound, restrict $E$ to fine sectors $S_5, S_6, S_8$ and coarse layers $L_2, L_3, L_4$ to obtain the exact $3\times 3$ rational minor
$$E_{\mathrm{minor}} = \begin{pmatrix} 23/159 & -13/106 & -4/53 \\ 41/18603 & -11/954 & 268/2067 \\ 0 & 0 & -2/105 \end{pmatrix}, \qquad \det E_{\mathrm{minor}} = \frac{4}{150255} \ne 0.$$
Thus $\operatorname{rank} E \ge 3$, and combining both bounds gives $\operatorname{rank} D = \operatorname{rank} E = 3$. $\square$

The rank calculation is a statement about the image of $E$. Here $\operatorname{im}E=\ker P$, so the coarse observables generate every hidden direction after one fine step. The trace of $D$ measures the aggregate squared magnitude of that coupling. Individual observables can still lie in $\ker E=\ker D$, including the indicator of the $G$-invariant layer $L_1=\{S_1\}$.

---

## 8. Scope and Further Questions

The exact constants in Sections 3–7 concern the stated 228-dimensional Rubik cubie representation and the equal-weight 18-turn generating set. The scalar chain of Section 7.1 is a sector-label model. The results do not give a full-group spectral-gap bound, and they do not extend the exact constants to other representations or generating measures.

The block form from Section 7.4 also identifies the next term in the hierarchy. Relative to $\mathbb R^I=\operatorname{im}J\oplus\ker P$, write
$$K=\begin{pmatrix}\overline K&E^*\\E&K_{\mathrm h}\end{pmatrix}.$$
Block multiplication gives
$$RK^3J-\overline K^3=E^*E\overline K+\overline K E^*E+E^*K_{\mathrm h}E.$$
Indeed, the upper-left block of $K^2$ is $\overline K^2+E^*E$; multiplying once more gives the displayed identity. The two-step defect depends only on $E$, while the three-step expression also depends on the hidden dynamics $K_{\mathrm h}$.

The following questions remain:

1. **Other collision quotients.** Compute the hidden cross-sector mass ratio and closure defect for the remaining collision parameters $\alpha\in\{0,1,4/3,2\}$ and for non-edge collisions.
2. **Weighted generating measures.** Determine how the energy minimizer and closure defect vary when quarter and half turns receive unequal weights.
3. **Higher-order closure defects.** Characterize when $RK^mJ-\overline K^m$ has a positive or sign-controlled decomposition, and relate its hidden-state excursions to matrix-valued multi-step transport.
4. **Other representations.** Determine when energy-preserving spectral quotients of other finite-group representations and association schemes are strongly lumpable \cite{bannaiIto1984,godsilMartin1995quotients}.

## 9. Claim Status and Boundary

The exact aggregation, energy, and dynamical-closure statements have the following scope.

| Claim | Status |
|---|---|
| Orthogonal-projector mass aggregation and commutator-energy identities | Theorem |
| Exact Rubik $9\times 9$ transport matrix and ten-edge support | Theorem |
| Unique internal edge-hiding collision at $\alpha=2/3$ | Theorem |
| Affine energy polynomial, minimizer $72/115$, and six-layer mass internalization | Theorem |
| Two-step Gram identity $RK^2J-\overline K^2=E^*E$ | Theorem |
| Rubik closure-defect trace and maximal rank $\operatorname{rank}E=3$ | Theorem |
| Scalar two-step probability does not witness a matrix-valued route | Consequence of Papers III and XX |
| Three-step block expansion | Manuscript identity |

The scalar chain is a sector-label model. The matrix-valued group-word products of \cite{paper3,paper20} remain a separate layer, and the exact constants remain those of the stated 228-dimensional representation and equal-weight 18-turn set.

## 10. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite) provides the companion under `experiments/paper19/`. Its Lean sources use fixed Paper I and Paper II inputs \cite{paper1,paper2} to establish the declared finite identities, exact Rubik weights, collision and energy values, two-step Gram defect, and maximal-rank conclusion. `FORMALIZATION_MAP.md` gives the statement-to-source correspondence; the companion README indexes the exact rational control, locked dependencies, and reproduction commands.

## 11. Conclusion

The exact transport weights preserve one-step Frobenius mass under projector aggregation and preserve commutator energy when the spectral coordinate is constant on each collision class. Those properties do not force the scalar dynamics to close under quotienting. For the canonical six-layer Rubik quotient, the failure is exactly the positive Gram operator $E^*E$. Its trace and rank are
$$\mathcal{L}(P,K)=\frac{2902418293}{25378584660},\qquad \operatorname{rank}E=3.$$
Thus the Gram defect of the intertwining residual is the quantity that separates exact aggregation and energy fidelity from dynamical closure.

## Appendix A: Exact One-Step Transport Data

**Table A.1: Exact $9\times 9$ rational transport matrix $W_{ij}$ (with row sums $18d_i$).**

| $i \backslash j$ | $S_1$ | $S_2$ | $S_3$ | $S_4$ | $S_5$ | $S_6$ | $S_7$ | $S_8$ | $S_9$ | Row sum $18 d_i$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $S_1$ | $360$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $360$ |
| $S_2$ | $0$ | $88/3$ | $0$ | $0$ | $8/3$ | $4$ | $0$ | $0$ | $0$ | $36$ |
| $S_3$ | $0$ | $0$ | $468$ | $0$ | $0$ | $78$ | $156$ | $0$ | $0$ | $702$ |
| $S_4$ | $0$ | $0$ | $0$ | $312$ | $0$ | $144$ | $0$ | $0$ | $12$ | $468$ |
| $S_5$ | $0$ | $8/3$ | $0$ | $0$ | $22/3$ | $8$ | $0$ | $0$ | $0$ | $18$ |
| $S_6$ | $0$ | $4$ | $78$ | $144$ | $8$ | $312$ | $156$ | $0$ | $0$ | $702$ |
| $S_7$ | $0$ | $0$ | $156$ | $0$ | $0$ | $156$ | $678$ | $0$ | $198$ | $1188$ |
| $S_8$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $48$ | $96$ | $144$ |
| $S_9$ | $0$ | $0$ | $0$ | $12$ | $0$ | $0$ | $198$ | $96$ | $180$ | $486$ |

**Table A.2: Four-block decomposition of off-diagonal and diagonal transport weights.**

| Entry | $W^{\mathrm{cp}}$ | $W^{\mathrm{ep}}$ | $W^{\mathrm{co}}$ | $W^{\mathrm{eo}}$ | Total $W_{ij}$ |
|---|---:|---:|---:|---:|---:|
| **Off-diagonal edges** | | | | | |
| $S_2\text{--}S_5$ | $0$ | $0$ | $0$ | $8/3$ | $8/3$ |
| $S_2\text{--}S_6$ | $0$ | $0$ | $0$ | $4$ | $4$ |
| $S_3\text{--}S_6$ | $0$ | $72$ | $0$ | $6$ | $78$ |
| $S_3\text{--}S_7$ | $0$ | $144$ | $0$ | $12$ | $156$ |
| $S_4\text{--}S_6$ | $0$ | $144$ | $0$ | $0$ | $144$ |
| $S_4\text{--}S_9$ | $0$ | $0$ | $12$ | $0$ | $12$ |
| $S_5\text{--}S_6$ | $0$ | $0$ | $0$ | $8$ | $8$ |
| $S_6\text{--}S_7$ | $0$ | $144$ | $0$ | $12$ | $156$ |
| $S_7\text{--}S_9$ | $192$ | $0$ | $6$ | $0$ | $198$ |
| $S_8\text{--}S_9$ | $96$ | $0$ | $0$ | $0$ | $96$ |
| **Diagonal retention** | | | | | |
| $S_1\text{--}S_1$ | $144$ | $216$ | $0$ | $0$ | $360$ |
| $S_2\text{--}S_2$ | $0$ | $0$ | $0$ | $88/3$ | $88/3$ |
| $S_3\text{--}S_3$ | $0$ | $432$ | $0$ | $36$ | $468$ |
| $S_4\text{--}S_4$ | $0$ | $288$ | $24$ | $0$ | $312$ |
| $S_5\text{--}S_5$ | $0$ | $0$ | $0$ | $22/3$ | $22/3$ |
| $S_6\text{--}S_6$ | $0$ | $288$ | $0$ | $24$ | $312$ |
| $S_7\text{--}S_7$ | $240$ | $360$ | $48$ | $30$ | $678$ |
| $S_8\text{--}S_8$ | $48$ | $0$ | $0$ | $0$ | $48$ |
| $S_9\text{--}S_9$ | $144$ | $0$ | $36$ | $0$ | $180$ |

## Appendix B: Collision Censuses

**Table B.1: Distinct real collision parameters and edge--parameter incidences for the ten direct edges.**

| Distinct Parameter $\alpha^*$ | Hidden Direct Edges at $\alpha^*$ | Incidence Count | Undirected Hidden Mass | Directed Hidden Mass |
|---|---|---:|---:|---:|
| $0$ (pure $HT$) | $S_2\text{--}S_5$ ($8/3$), $S_3\text{--}S_6$ ($78$), $S_7\text{--}S_9$ ($198$) | $3$ | $836/3$ | $1672/3$ |
| $2/3$ (canonical average) | $S_5\text{--}S_6$ ($8$), $S_6\text{--}S_7$ ($156$), $S_8\text{--}S_9$ ($96$) | $3$ | $260$ | $520$ |
| $1$ (pure $QT$) | $S_4\text{--}S_6$ ($144$) | $1$ | $144$ | $288$ |
| $4/3$ | $S_4\text{--}S_9$ ($12$) | $1$ | $12$ | $24$ |
| $2$ | $S_3\text{--}S_7$ ($156$) | $1$ | $156$ | $312$ |
| *(none)* | $S_2\text{--}S_6$ (parallel, $\Delta\lambda \equiv 1/3$) | $0$ | — | — |
| **Total** | **9 edge–parameter incidences on 5 distinct parameters** | **9** | — | — |

**Table B.2: Complete census of all seven spectral collision points in $[0,1]$.**

| Collision Parameter $\alpha$ | Location in $[0,1]$ | Hidden Direct Edges | Hidden Undirected Mass | Hidden Directed Mass |
|---|---|---|---:|---:|
| $0$ (pure $HT$) | Left endpoint | $S_2\text{--}S_5$, $S_3\text{--}S_6$, $S_7\text{--}S_9$ ($3$ edges) | $836/3$ | $1672/3$ |
| $2/7$ | Internal | None ($0$ edges) | $0$ | $0$ |
| $2/5$ | Internal | None ($0$ edges) | $0$ | $0$ |
| $1/2$ | Internal | None ($0$ edges) | $0$ | $0$ |
| **$2/3$ (canonical average)** | **Unique internal** | **$S_5\text{--}S_6$, $S_6\text{--}S_7$, $S_8\text{--}S_9$ ($3$ edges)** | **$260$** | **$520$** |
| $4/5$ | Internal | None ($0$ edges) | $0$ | $0$ |
| $1$ (pure $QT$) | Right endpoint | $S_4\text{--}S_6$ ($1$ edge) | $144$ | $288$ |

## Appendix C: Edgewise Energy Derivatives

**Table C.1: Exact edge-by-edge derivative contributions to $\mathcal{T}'(2/3)=280/9$.**

| Direct Edge | Weight $W_{ij}$ | $\lambda_i(2/3)-\lambda_j(2/3)$ | Slope $\lambda'_i - \lambda'_j$ | $\mathcal{T}'_{ij}(2/3)$ | Sign |
|---|---:|---:|---:|---:|---|
| $S_2\text{--}S_5$ | $8/3$ | $1/3$ | $1/2$ | $+16/9$ | $+$ |
| $S_2\text{--}S_6$ | $4$ | $1/3$ | $0$ | $0$ | $0$ |
| $S_3\text{--}S_6$ | $78$ | $2/9$ | $1/3$ | $+208/9$ | $+$ |
| $S_3\text{--}S_7$ | $156$ | $2/9$ | $-1/6$ | $-208/9$ | $-$ |
| $S_4\text{--}S_6$ | $144$ | $1/9$ | $-1/3$ | $-64/3$ | $-$ |
| $S_4\text{--}S_9$ | $12$ | $1/3$ | $-1/2$ | $-8$ | $-$ |
| $S_5\text{--}S_6$ | $8$ | $0$ | $-1/2$ | $0$ | $0$ |
| $S_6\text{--}S_7$ | $156$ | $0$ | $-1/2$ | $0$ | $0$ |
| $S_7\text{--}S_9$ | $198$ | $2/9$ | $1/3$ | $+176/3$ | $+$ |
| $S_8\text{--}S_9$ | $96$ | $0$ | $-1$ | $0$ | $0$ |
| **Total** | — | — | — | **$+280/9$** | **$+$** |

## Appendix D: Six-Layer Coarse Transport Matrix

**Table D.1: Exact $6\times 6$ coarse transport matrix $W^{(6)}_{CD}$ at $\alpha=2/3$. The layers are $L_1=\{S_1\}$, $L_2=\{S_2\}$, $L_3=\{S_3\}$, $L_4=\{S_4\}$, $L_5=\{S_5,S_6,S_7\}$, and $L_6=\{S_8,S_9\}$.**

| $C \backslash D$ | $L_1$ ($1$) | $L_2$ ($8/9$) | $L_3$ ($7/9$) | $L_4$ ($2/3$) | $L_5$ ($5/9$) | $L_6$ ($1/3$) | Row sum $18 d_C$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $L_1$ | $360$ | $0$ | $0$ | $0$ | $0$ | $0$ | $360$ |
| $L_2$ | $0$ | $88/3$ | $0$ | $0$ | $20/3$ | $0$ | $36$ |
| $L_3$ | $0$ | $0$ | $468$ | $0$ | $234$ | $0$ | $702$ |
| $L_4$ | $0$ | $0$ | $0$ | $312$ | $144$ | $12$ | $468$ |
| $L_5$ | $0$ | $20/3$ | $234$ | $144$ | $3976/3$ | $198$ | $1908$ |
| $L_6$ | $0$ | $0$ | $0$ | $12$ | $198$ | $420$ | $630$ |

## Appendix E: Layerwise Two-Step Defects

**Table E.1: Exact diagonal entries of the two-step defect and its trace.**

| Coarse Layer $C$ | Eigenvalue | Diagonal Defect $(RK^2J - \overline{K}^2)_{CC}$ | Decimal Value |
|---|---:|---:|---:|
| $L_1 = \{S_1\}$ | $1$ | $0$ | $0$ |
| $L_2 = \{S_2\}$ | $8/9$ | $1835/167427$ | $0.010960$ |
| $L_3 = \{S_3\}$ | $7/9$ | $61/94446$ | $0.000646$ |
| $L_4 = \{S_4\}$ | $2/3$ | $3050144/76179285$ | $0.040039$ |
| $L_5 = \{S_5, S_6, S_7\}$ | $5/9$ | $137087921/13665391740$ | $0.010032$ |
| $L_6 = \{S_8, S_9\}$ | $1/3$ | $4750/90153$ | $0.052688$ |
| **Trace = $\mathcal{L}(P,K)$** | — | **$2902418293/25378584660$** | **$0.114365$** |
