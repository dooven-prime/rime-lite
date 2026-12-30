# Pair-Chain Transfer Operators and Random Synchronization

### Diffusive pair absorption, distance-layer envelopes, and sharp Perron bounds

**WuJun Chen**

Independent Researcher

*RIME Paper XXVI, version 2.0. Pair-chain transfer operators for random synchronization, with distance-layer absorption envelopes and sharp Perron bounds.*

***

## Abstract

For a synchronizing automaton driven by independent uniform letters, let $D$ be the maximum over pairs of their shortest merging-word lengths. Every pair's survival probability is bounded by that of a depth-$D$ distance-reset chain. This gives sharp bounds $H_2(A)\le(k^{D+1}-k)/(k-1)$ for the worst-pair mean and $\rho(Q_A)\le\lambda_{k,D}$ for the Perron root, where $k$ is the alphabet size and $\lambda_{k,D}$ is the comparison chain's Perron root. Equality in either bound is equivalent to a nonempty forward-closed set of pairs realizing the extremal transitions. For the Černý family the gap is asymptotic to $\pi^2/(8n^3)$, with a second-order refinement; for the advance/reset family it is asymptotic to $2^{-n}$. The corresponding gap--mean products tend to $\pi^2/8$ and $1$. We also characterize equality in the reset-word bound for the mean global synchronization time.

**Keywords:** synchronizing automata; pair automaton; transfer operator; Perron--Frobenius theory; absorbing Markov chains; pattern waiting time; Černý automata.

## Notation Table

| Symbol | Meaning |
|---|---|
| $A=(Q,\Sigma,\delta)$ | complete deterministic finite automaton |
| $n=|Q|$, $k=|\Sigma|$ | state and alphabet sizes |
| $rt(A)$ | shortest reset-word length |
| $d_2(x,y)$ | shortest word merging the pair $\{x,y\}$ |
| $D_2(A)$ | $\max_{x\ne y}d_2(x,y)$ |
| $\mathcal P_2(Q)$ | unordered distinct pairs of states |
| $\widehat T_A$ | transient pair multigraph adjacency |
| $Q_A=\widehat T_A/k$ | uniform random-letter transient matrix |
| $\tau_p$ | random absorption time from pair $p$ |
| $H_2(A)$ | worst-pair mean $\max_pE[\tau_p]$ |
| $\tau_{\mathrm{sync}}$ | first time all pairs have merged under one common random word |
| $E[\tau_{\mathrm{sync}}]$ | mean global random synchronization time |
| $\rho(Q_A)$ | Perron root of the transient matrix |
| $M_{k,D}$ | distance-reset mean $(k^{D+1}-k)/(k-1)$ |
| $\lambda_{k,D}$ | Perron root of the distance-reset chain of depth $D$ |
| $T_D$ | waiting time for $D$ consecutive successes of probability $1/k$ |

## 1. Introduction

A synchronizing automaton admits a word that sends all states to one state. Its reset threshold $rt(A)$ is the length of a shortest such word \cite{cerny1964,volkov2008}. Under random input the relevant times are different: a pair merges on hitting the diagonal, and the full image collapses only when all pairs have merged under the same input.

The unordered-pair transfer matrix turns independent uniform input into a finite absorption problem. Our comparison uses the shortest merging distance of each pair, rather than one word that resets the full state set. A letter on a shortest path decreases the distance by one; treating every other letter as a return to the largest distance gives the extremal chain in Section 6. This comparison determines when both the mean and Perron bounds are attained.

Two examples show how differently absorption can behave. The Černý family has quadratic reset length and cubic worst-pair mean, whereas the advance/reset family has linear reset length and exponential mean. Sections 4 and 5 calculate their Perron gaps; Appendix A derives the uniform estimates for the Černý expansion.

### 1.1. Related work

The pair graph is classical in deterministic synchronization, where it supports pair-merging distances and reset-word arguments \cite{volkov2008,gonzeEtAl2019,ananichevVolkovZaks2007}. Paper XXIII \cite{paper23} retains marked transformation kernels and Schreier-corridor geometry for controlled pair hitting. Here every letter-preserving pair transition is kept with its integer multiplicity and then normalized to a substochastic matrix.

Gusev obtained the Černý worst-pair means under Bernoulli input and gave examples with exponential random synchronization time \cite{gusev2014}. Theorem 4.2 recovers the uniform-input specialization using the same boundary coordinates as the spectral analysis. The advance/reset family considered here realizes a consecutive-run waiting time and attains the distance-layer bounds. Studies of randomly sampled automata address a different source of randomness \cite{skvortsovZaks2010,berlinkovNicaud2018,chapuyPerarnau2025}.

The reset-word envelope uses classical border and overlap formulae for waiting for one prescribed word \cite{guibasOdlyzko1980,guibasOdlyzko1981Periods,guibasOdlyzko1981Overlap}. The spectral analysis uses standard tools for absorbing chains and nonnegative matrices \cite{kemenySnell1961,darrochSeneta1965,seneta1967,seneta2006}.

### 1.2. Corrections

Relative to the [version 1.0 deposit](https://doi.org/10.5281/zenodo.22637317), this version strengthens the pair bounds in Section 6 and characterizes equality. It also makes the transience hypothesis explicit in Proposition 2.4, justifies the Perron-root selections in Lemma 4.5 and Theorem 5.2, corrects the overlap citation, and gives a revised proof of the Černý expansion using a Perron-row norm estimate.

## 2. The exact pair-chain representation

Throughout, automata are complete and deterministic, with $n\ge2$ states and
alphabet size $k\ge2$.

Let $\mathcal P_2(Q)=\{\{x,y\}:x,y\in Q,\ x\ne y\}$. A letter either
sends $p=\{x,y\}$ to a distinct pair or merges it. Define the transition
and merge multiplicities by

$$
\widehat T_A[p,q]=\#\{a\in\Sigma:a(p)=q\},
\qquad
m_A(p)=\#\{a\in\Sigma:a(x)=a(y)\}.
$$

The row identity and corresponding transient matrix are

$$
\sum_q\widehat T_A[p,q]+m_A(p)=k,
\qquad Q_A=\frac1k\widehat T_A.
$$

The missing mass in row $p$ of $Q_A$ is the one-step absorption probability.

### Proposition 2.1 (exactness)

$\widehat T_A$ is the source-row adjacency matrix of the transient unordered-
pair multigraph, with one edge for every letter that preserves distinctness.

**Proof.** A deterministic letter maps each pair to exactly one image. If the
image is distinct it contributes one to exactly one matrix entry; otherwise it
contributes one to $m_A(p)$. Summing over letters gives the row identity. $\square$

### Proposition 2.2 (synchronization and transience)

For a finite complete deterministic automaton, the following are equivalent:

1. $A$ is synchronizing;
2. every distinct pair is mergeable by some word;
3. every state of the pair chain can reach absorption;
4. $\rho(Q_A)<1$.

**Proof.** A reset word merges every pair, so (1) implies (2). If every pair
is mergeable, repeatedly choose a pair in the current image and append a word
merging it; the image size strictly decreases, proving (2) implies (1).
Statements (2) and (3) are the same reachability assertion in the pair graph.
For a finite substochastic matrix, every state reaches missing row mass if and
only if there is no closed stochastic communicating class, which is
equivalent to spectral radius strictly below one. $\square$

### Proposition 2.3 (fundamental matrix)

Assume $A$ is synchronizing. The expectation vector
$h_p=E_p[\tau]$ is

$$
h=(I-Q_A)^{-1}\mathbf1
=\sum_{j\ge0}Q_A^j\mathbf1.
$$

**Proof.** First-step decomposition gives $h=\mathbf1+Q_Ah$.
Proposition 2.2 makes $I-Q_A$ invertible and the Neumann series convergent.
$\square$

For a single random input stream, couple all initial pairs with the same word
and define the global random synchronization time

$$
\tau_{\mathrm{sync}}=\max_{p\in\mathcal P_2(Q)}\tau_p.
$$

It follows that

$$
H_2(A)=\max_p E_p[\tau]\le E[\tau_{\mathrm{sync}}].
$$

The inequality can be strict because expectation does not commute with the
maximum.

### Proposition 2.4 (PF hitting sandwich)

Suppose $A$ is synchronizing and $Q_A$ is irreducible, and let $v>0$ be a
right Perron vector. Thus $\rho(Q_A)<1$ by Proposition 2.2. Then

$$
\frac1{1-\rho(Q_A)}
\le H_2(A)
\le\frac{v_{\max}}{v_{\min}}
\frac1{1-\rho(Q_A)}.
$$

**Proof.** The fundamental matrix $N=(I-Q_A)^{-1}$ is nonnegative and has
spectral radius $(1-\rho)^{-1}$. Its infinity norm is the maximum row sum,
which equals $H_2(A)$, proving the lower bound. Since
$\mathbf1\le v/v_{\min}$,

$$
N\mathbf1\le\frac{Nv}{v_{\min}}
=\frac{v}{v_{\min}(1-\rho)},
$$

which gives the upper bound. $\square$

The eigenvector ratio is essential. Reversibility can make spectral analysis
easier, but does not by itself bound $v_{\max}/v_{\min}$ uniformly.

## 3. Four inequivalent synchronization scales

The pair-chain representation makes four scales visible:

$$
D_2(A)=\max_{x\ne y}d_2(x,y),
\qquad rt(A),
\qquad H_2(A),
\qquad E[\tau_{\mathrm{sync}}].
$$

$D_2(A)$ is optimal control for one pair. $rt(A)$ is optimal simultaneous
control of the full state set. $H_2(A)$ is the worst-pair mean under a fixed
random policy, while $E[\tau_{\mathrm{sync}}]$ is the mean time for all pairs
to merge under the same random word.

Every reset word merges every pair, hence

$$
D_2(A)\le rt(A).
$$

The inequality is generally strict. For the Černý family
\cite{cerny1964,casasMontoya2018},

$$
D_2(C_n)=\frac{n(n-1)}2,
\qquad rt(C_n)=(n-1)^2.
$$

There is a one-sided comparison: every pair needs at least its shortest
merging-word length before absorption, and successive pair mergers reduce
the current image in at most $n-1$ stages. Thus

$$
D_2(A)\le H_2(A),
\qquad
rt(A)\le(n-1)D_2(A)\le(n-1)H_2(A).
$$

The two families in Figure 1 reverse the ordering between reset length and
random absorption. For all sufficiently large $n$,

$$
rt(R_n)=n-1<rt(C_n)=(n-1)^2,
\qquad
H_2(R_n)=2^n-2>H_2(C_n).
$$

![Exact reset thresholds and worst-pair means for $C_n$ and $R_n$ on a
common log scale. Among the displayed sizes, $R_n$ has the shorter reset
threshold throughout and the larger worst-pair mean from $n=10$ onward.](../../figures/paper26/v2/fig1_scale_comparison.pdf)

## 4. The diffusive Černý pair chain

Let $C_n$ have state set $\mathbb Z/n\mathbb Z$ and two letters:

$$
a(x)=x+1\pmod n,\qquad
b(n-1)=0,
\qquad b(x)=x\quad(x\ne n-1).
$$

### Lemma 4.1 (phase reduction)

Let $H(i,j)=E_{\{i,j\}}[\tau]$ for $0\le i<j\le n-1$, and let
$g(d)=H(0,d)$. While $j<n-1$, the letter $b$ is a self-loop and $a$ moves
both coordinates forward, so first-step decomposition gives

$$
H(i,j)=2+H(i+1,j+1).
$$

Solving this recurrence together with the boundary equations at $j=n-1$
gives the exact phase formula

$$
H(i,j)=g(j-i)-2i.
$$

In particular $H(i,j)\le g(j-i)$, so a worst pair can always be chosen with
left endpoint $0$.

**Proof.** The displayed first-step equation follows from
$H=1+\frac12H+\frac12H\circ a$. At the defect boundary, $a$ sends
$\{i,n-1\}$ to $\{0,i+1\}$ and $b$ sends it to $\{0,i\}$; substituting
$H(i,j)=g(j-i)-2i$ into these boundary equations reduces them exactly to the
recurrence for $g$ below. Uniqueness of the finite absorbing-chain system
proves the formula. $\square$

### Theorem 4.2 (Gusev's uniform-input worst-pair mean, recovered)

For $n\ge3$,

$$
H_2(C_n)
=n^3-\frac32n^2+\frac{n\bmod2}{2}.
$$

This is the uniform-input specialization of Gusev's Bernoulli-input
worst-pair formula \cite{gusev2014}. The proof below recovers it directly in
the pair-transfer coordinates used here.

**Proof.** By Lemma 4.1, it suffices to compute
$g(d)=E_{\{0,d\}}[\tau]$ for $1\le d\le n-1$. Substitution into the
defect-boundary equations gives

$$
g(d)=2(n-1-d)+1
+\frac{g(n-d)+g(n-1-d)}2,
\qquad 1\le d\le n-2,
$$

with

$$
g(n-1)=1+\frac{g(1)}2.
$$

Direct substitution verifies the unique solution

$$
g(d)=2d\bigl(2n(n-1)-(2n-1)d\bigr).
$$

This concave quadratic is maximized at the central integer distance. Evaluating
at that distance gives the displayed parity-sensitive formula. $\square$

### Lemma 4.3 (boundary generating-function collapse)

For $0\le x<x+d\le n-1$, let

$$
F_{x,d}(z)=E_{\{x,x+d\}}[z^\tau],
\qquad G_d(z)=F_{0,d}(z).
$$

If $x<n-1-d$, first-step decomposition gives

$$
F_{x,d}(z)=\frac z2F_{x,d}(z)+\frac z2F_{x+1,d}(z),
$$

and hence, with $c_d(z)=(z/(2-z))^{n-1-d}$,

$$
G_d=\frac z2c_d(G_{n-d}+G_{n-1-d})\quad(1\le d\le n-2),
$$

while

$$
G_{n-1}=\frac z2(G_1+1).
$$

Let $C_n(z)=\operatorname{diag}(c_1(z),\ldots,c_{n-1}(z))$ and define the
symmetric $(n-1)\times(n-1)$ matrix $R_0$ by

$$
R_0[d,n-d]=1\quad(1\le d\le n-1),
$$

and

$$
R_0[d,n-1-d]=1\quad(1\le d\le n-2),
$$

with all other entries zero. Then the boundary system is

$$
\left(I-\frac z2C_n(z)R_0\right)G(z)=\frac z2e_{n-1}.
$$

**Proof.** In the interior, $b$ fixes the pair and $a$ advances both
coordinates. Iterating the displayed interior identity reaches the unique
boundary pair containing $n-1$. At that boundary, $a$ gives the
$n-d$ term, $b$ gives the $n-1-d$ term, and for $d=n-1$ the latter transition
is absorption. $\square$

### Lemma 4.4 (exact base spectrum)

Put $\theta=\pi/(2n-1)$. The eigenpairs of $R_0/2$ are

$$
\lambda_k=(-1)^{k+1}\cos(k\theta),
\qquad u_k(d)=\sin(2kd\theta),
\quad 1\le k,d\le n-1.
$$

In particular the base Perron eigenvalue and a positive Perron vector are

$$
\rho_0=\cos\theta,
\qquad u_1(d)=\sin(2d\theta)>0.
$$

**Proof.** For $d<n-1$, the two nonzero entries in row $d$ give

$$
(R_0u_k)(d)=u_k(n-d)+u_k(n-1-d)
=2(-1)^{k+1}\cos(k\theta)u_k(d).
$$

The last row gives the same identity using
$u_k(1)=2(-1)^{k+1}\cos(k\theta)u_k(n-1)$. The sine vectors are mutually
orthogonal by the finite sine identity

$$
\sum_{d=1}^{n-1}\sin(2kd\theta)\sin(2\ell d\theta)
=\frac{2n-1}{4}\,\delta_{k\ell}.
$$

They are therefore nonzero and form an eigenbasis, giving the full spectrum.
Positivity identifies $k=1$ as the Perron mode. $\square$

### Lemma 4.5 (Perron pole and pencil root)

For $n\ge3$ and $0<z<2$, define

$$
S_n(z)=\frac z2C_n(z)^{1/2}R_0C_n(z)^{1/2}.
$$

The transient pair matrix is primitive and satisfies
$1/2<\rho(Q_{C_n})<1$.

The equation $\lambda_{\max}(S_n(z))=1$ has a unique solution in
$(0,2)$, and

$$
1<z_*=\rho(Q_{C_n})^{-1}<2.
$$

This is the first positive zero of $\det(I-S_n(z))$ in that domain and the
common, nonremovable positive pole of the pair-hitting generating functions.

**Proof.** *Pair-graph connectivity.* Put $m=\lfloor n/2\rfloor$. The
pairs at each cyclic distance $d\in\{1,\ldots,m\}$ form one orbit of the
rotation $a$, and every such orbit is strongly connected using powers of
$a$. For $2\le d\le m$, rotate $\{0,d\}$ to $\{n-1,d-1\}$ and apply $b$;
the result is $\{0,d-1\}$. For $1\le d<m$, rotate $\{0,d\}$ to
$\{n-1-d,n-1\}$ and apply $b$; the result is $\{0,n-1-d\}$, at cyclic
distance $d+1$. All these pairs remain distinct. Thus adjacent distance
orbits communicate in both directions, proving irreducibility. The
$b$-self-loop at $s=\{0,1\}$ gives aperiodicity, hence primitivity.

*Spectral interval.* Write $Q=Q_{C_n}$, $\rho=\rho(Q)$, and choose right
and left Perron vectors $u,\ell>0$ with $\ell^Tu=1$. The one-step
absorption vector is
$\beta=\mathbf1-Q\mathbf1=\tfrac12 e_{\{0,n-1\}}$. Consequently

$$
(1-\rho)\ell^T\mathbf1=\ell^T\beta>0,
\qquad
\rho u_s=\tfrac12 u_s+\tfrac12u_{a(s)}>\tfrac12u_s.
$$

These inequalities give $1/2<\rho<1$, so
$\zeta=\rho^{-1}\in(1,2)$ independently of any pencil-root calculation.

*Homogeneous elimination and root selection.* Apply the elimination of
Lemma 4.3 to $u=\zeta Qu$, assigning value zero to the absorbed state.
With $w_d=u_{\{0,d\}}>0$ and $B_n(z)=(z/2)C_n(z)R_0$, its homogeneous
boundary equation is

$$
B_n(\zeta)w=w.
$$

In particular, the last row is $w_{n-1}=(\zeta/2)w_1$, with no absorption
constant. No pole limit is used in this elimination: $2-\zeta>0$.
For every $0<z<2$, the diagonal matrix $C_n(z)$ is positive and

$$
C_n(z)^{-1/2}B_n(z)C_n(z)^{1/2}=S_n(z).
$$

The support of $R_0$ is connected: for $1\le d\le n-2$, it contains the
two-step walk $d\to n-1-d\to d+1$. Thus $S_n(z)$ is irreducible.
The positive vector $C_n(\zeta)^{-1/2}w$ identifies its eigenvalue $1$ as
the Perron eigenvalue, not a different determinant root.
Every nonzero entry of $S_n(z)$ strictly increases on $(0,2)$. Evaluating
the Rayleigh quotient at a positive Perron vector therefore shows that
$\lambda_{\max}(S_n(z))$ is strictly increasing. Since
$\lambda_{\max}(S_n(1))=\cos(\pi/(2n-1))<1$, its unique crossing of $1$
is $z_*=\zeta$. For $0<z<z_*$, every eigenvalue has modulus below $1$, so
$\det(I-S_n(z))\ne0$.

*Nonremovable generating-function pole.* The full vector of pair-hitting
generating functions is
$F(z)=z(I-zQ)^{-1}\beta$ for $0\le z<\zeta$. Simplicity of the Perron
eigenvalue gives, as $z\uparrow\zeta$,

$$
F_p(z)=\frac{z\,u_p(\ell^T\beta)}{1-z\rho}+O(1).
$$

The numerator is strictly positive for every pair $p$. Thus the pole cannot
cancel in any component, and the power series all have radius $\zeta$.
This identifies the pencil crossing with the actual positive Perron pole.
$\square$

For $n=2$, the sole transient pair has $Q_{C_2}=[1/2]$ and
$S_2(z)=[z/2]$, so the root is $z_*=2$. This exceptional endpoint is why
Lemma 4.5 specifies $n\ge3$.

### Theorem 4.6 (Černý PF asymptotic)

Let $\rho_n=\rho(Q_{C_n})$. Then

$$
1-\rho_n=\frac{\pi^2}{8n^3}(1+o(1)).
$$

Consequently

$$
(1-\rho_n)H_2(C_n)\longrightarrow\frac{\pi^2}{8}.
$$

**Proof.** By Lemmas 4.3 and 4.5, $z_*=1+\varepsilon_*$ is characterized by

$$
\lambda_{\max}(S_n(1+\varepsilon_*))=1,
\qquad \rho_n=z_*^{-1}.
$$

Lemma 4.4 identifies the simple base Perron eigenvalue
$\rho_0=\cos(\pi/(2n-1))$. In its normalized sine eigenbasis, the uniform
perturbation estimate proved in Appendix A gives, for
$\varepsilon=O(n^{-3})$,

$$
\lambda_{\max}(S_n(1+\varepsilon))
=\rho_0+\mu_0\varepsilon+O(n^2\varepsilon^2),
\qquad
\mu_0=\rho_0\left(n-\frac12\right)+O(n^{-3}).
$$

The root-window argument in Appendix A first shows
$\varepsilon_*=O(n^{-3})$, so this estimate may be evaluated at the root.
Writing $\delta=1-\rho_0=\Theta(n^{-2})$ gives

$$
\delta=\mu_0\varepsilon_*+O(n^2\varepsilon_*^2),
\qquad
\varepsilon_*=\frac{\delta}{\mu_0}(1+o(1)).
$$

Since $1-\rho_n=\varepsilon_*/(1+\varepsilon_*)$, it follows that

$$
1-\rho_n
=\frac{1-\rho_0}{\rho_0(n-1/2)}(1+o(1))
=\frac{\pi^2}{8n^3}(1+o(1)).
$$

The product limit follows from Theorem 4.2. $\square$

Theorem A.1 gives the second-order expansion. In particular, the relative
$n^{-1}$ term in $(1-\rho_n)H_2(C_n)$ cancels, and the relative $n^{-2}$
coefficient is $\pi^2/24-3/4$.

## 5. The rare-run regime

Let $R_n$ have states $\{0,\ldots,n-1\}$, put $z=n-1$, and define

$$
a(i)=\begin{cases}i+1,&i<z,\\z,&i=z,\end{cases}
\qquad
b(i)=\begin{cases}0,&i<z,\\z,&i=z.\end{cases}
$$

### Theorem 5.1 (linear reset, exponential absorption)

For $n\ge2$,

$$
rt(R_n)=n-1,
\qquad H_2(R_n)=E[\tau_{\mathrm{sync}}]=2^n-2.
$$

**Proof.** The word $a^{n-1}$ sends every state to $z$, so
$rt(R_n)\le n-1$. The pair $\{0,z\}$ cannot merge before the first coordinate
has advanced $n-1$ times without an intervening $b$, giving the reverse
inequality.

Under random letters, $z$ remains fixed. Starting from $\{0,z\}$, letter $a$
advances the first coordinate and letter $b$ resets it to zero. Absorption is
therefore the waiting time for a run of $n-1$ consecutive $a$'s. The standard
run recurrence gives

$$
E[T_r]=2+2^2+\cdots+2^r=2^{r+1}-2.
$$

With $r=n-1$, this is $2^n-2$. The whole automaton synchronizes exactly at
the first run of $n-1$
copies of $a$: state $0$ cannot reach the fixed state $z$ sooner, whereas
such a run sends every state to $z$. Hence the worst-pair and global means
coincide: every pair absorbs no later than this run, and the pair $\{0,z\}$
absorbs exactly then.
$\square$

### Theorem 5.2 (rare-run PF gap)

For $n\ge2$, let $\rho_n=\rho(Q_{R_n})$. The number $x_n=2\rho_n$ is the
unique positive root of

$$
x^{n-1}-\sum_{j=0}^{n-2}x^j=0.
$$

For $n=2$, $x_n=1$ and $\rho_n=1/2$. For $n\ge3$, $1<x_n<2$.
In every case,

$$
2(1-\rho_n)(2\rho_n)^{n-1}=1
$$

and hence

$$
1-\rho_n
=2^{-n}\bigl(1+O(n2^{-n})\bigr).
$$

In particular,

$$
(1-\rho_n)H_2(R_n)\longrightarrow1.
$$

**Proof.** Ordering transient pairs by whether they contain $z$, the full
matrix is block triangular. The block on pairs not containing $z$ is
nilpotent: $b$ merges such a pair, and repeated $a$ steps eventually reach
a pair containing $z$. Hence the irreducible $z$-pair block carries the
Perron root. It consists of
$\{0,z\},\ldots,\{n-2,z\}$. With $v_0=1$, its right eigenvector recurrence is

$$
v_{j+1}=2\rho_nv_j-1,
$$

and therefore, without division,

$$
v_j=x_n^j-\sum_{\ell=0}^{j-1}x_n^\ell,
\qquad x_n=2\rho_n,
$$

where the sum is empty for $j=0$. The absorbing boundary $v_{n-1}=0$
gives the stated polynomial. For positive $x$, its root condition is
$\sum_{j=1}^{n-1}x^{-j}=1$, whose left side is strictly decreasing.
For $n=2$ the root is $1$; for $n\ge3$, the values at $1$ and $2$ lie
strictly above and below $1$. This selects the Perron root independently
of any subsequent algebraic transformation. Multiplying the polynomial by
$x-1$ gives $(2-x)x^{n-1}=1$. For $n\ge3$ this transformation adds the
extraneous root $x=1$, which is not the selected root.

It remains to justify the asymptotic scale before expanding. Put
$\varepsilon_n=1-\rho_n$ and
$f_n(e)=2e[2(1-e)]^{n-1}$. For $n\ge3$,

$$
f_n(2^{-n})<1,
\qquad
f_n(2^{1-n})=2(1-2^{1-n})^{n-1}>1.
$$

The second inequality is direct for $n=3$; for $n\ge4$, Bernoulli's
inequality gives the lower bound $2[1-(n-1)2^{1-n}]>1$.
Since $f_n$ is strictly increasing for $0<e<1/n$ and
$2^{1-n}<1/n$, these bounds isolate a root in
$(2^{-n},2^{1-n})$. It corresponds to $x=2(1-e)\in(1,2)$, so it is the
selected root. Hence $\varepsilon_n=O(2^{-n})$ and

$$
\varepsilon_n
=2^{-n}(1-\varepsilon_n)^{-(n-1)}
=2^{-n}\bigl(1+O(n2^{-n})\bigr).
$$

The product limit follows from Theorem 5.1. $\square$

The same root is the distance-reset Perron root $\lambda_{2,n-1}$ of
Section 6. For $R_n$ one has $D_2(R_n)=rt(R_n)=n-1$. The sink-containing
pair block realizes the extremal distance-reset chain exactly.

### Corollary 5.3 (separation from deterministic reset length)

A polynomial bound on reset length does not imply a polynomial bound on
either random-input mean or an inverse-polynomial lower bound on the Perron
gap. Indeed, $R_n$ has linear reset length, exponential worst-pair and
global means, and an exponentially small gap.

## 6. Distance-layer envelopes

Throughout this section, $n\ge2$ and $k\ge2$. The shortest pair-merging
distance controls random absorption without the full reset threshold. Write
$D=D_2(A)$ and $d(p)=d_2(x,y)$ for a transient pair $p=\{x,y\}$, and set
the distance of the absorbed state equal to zero. For every transient pair
there is at least one letter that decreases this distance by one, while
every other letter produces a distance at most $D$. The extremal random
distance process therefore decreases the distance by one with probability
$1/k$ and resets it to $D$ with probability $(k-1)/k$. This is the distance
process of the sink-containing pair block of the advance/reset family of
depth $D$.

Let $s_t(j)$ be the probability that the extremal process, started at
distance $j$, has not been absorbed after $t$ steps. Then $s_t(0)=0$,
$s_0(j)=1$ for $j\ge1$, and

$$
s_{t+1}(j)
=\frac{s_t(j-1)+(k-1)s_t(D)}{k}.
$$

Let $T_D$ be the waiting time for $D$ consecutive successes in a sequence of
independent trials of success probability $1/k$. Started at distance $D$,
the extremal process is absorbed exactly at that waiting time.

### Theorem 6.1 (distance-layer survival comparison)

Let $A$ be a synchronizing automaton with $k\ge2$ letters, and put
$D=D_2(A)$. For every transient pair $p$ and every integer $t\ge0$,

$$
P_p(\tau_p>t)
\le s_t\bigl(d(p)\bigr)
\le P(T_D>t).
$$

**Proof.** First, $s_t(j)$ is nondecreasing in $j$. This is immediate for
$t=0$. If it holds at time $t$, then the recurrence and the inductive
monotonicity give the claim at time $t+1$.

The survival comparison is proved by induction on $t$. At time $0$ both
sides equal $1$. Assume the claim at time $t$. First-step decomposition
gives

$$
P_p(\tau_p>t+1)
=\frac1k\sum_{a\in\Sigma}P_{a(p)}(\tau>t),
$$

where the summand is zero if $a$ absorbs $p$. At least one letter sends $p$
to distance $d(p)-1$ or to absorption, and every image has distance at most
$D$. The inductive bound and the monotonicity of $s_t$ therefore give

$$
P_p(\tau_p>t+1)
\le\frac{s_t\bigl(d(p)-1\bigr)+(k-1)s_t(D)}{k}
=s_{t+1}\bigl(d(p)\bigr).
$$

The second inequality is the same monotonicity, since $d(p)\le D$. Started
at distance $D$, the extremal survival probability is exactly
$P(T_D>t)$. $\square$

### Theorem 6.2 (sharp distance mean envelope)

Under the hypotheses of Theorem 6.1, every transient pair satisfies

$$
E_p[\tau_p]
\le
\frac{k^{D+1}-k^{D-d(p)+1}}{k-1}.
$$

In particular,

$$
H_2(A)\le M_{k,D}
=\frac{k^{D+1}-k}{k-1}.
$$

Since $D_2(A)\le rt(A)$, this bound is at most the reset-word envelope of
Theorem 6.6. For every $k\ge2$ and $D\ge1$, the advance/reset automaton of
depth $D$ attains equality.

**Proof.** Summing the survival bound of Theorem 6.1 over $t\ge0$ gives
$E_p[\tau_p]\le\sum_{t\ge0}s_t(d(p))$. The right-hand side is the mean
absorption time $m_{d(p)}$ of the extremal chain. These means satisfy
$m_0=0$ and

$$
m_j=1+\frac{m_{j-1}+(k-1)m_D}{k}.
$$

The closed form

$$
m_j=\frac{k^{D+1}-k^{D-j+1}}{k-1}
$$

satisfies the same recurrence: the value at $j=D$ is $M_{k,D}$, and
substitution of the closed form at $j-1$ and at $D$ recovers the value at
$j$. The extremal chain is transient on its positive distances, since a run
of $D$ successes absorbs it from any starting distance. Its mean system
therefore has a unique solution. Taking $j=D$ gives the bound for $H_2(A)$.

The advance/reset automaton of depth $D$ has one advancing letter and
$k-1$ reset letters. The sink-containing pair block realizes the extremal
distance-reset chain exactly, and $D_2=D$. The worst-pair mean is therefore
$M_{k,D}$. $\square$

### Theorem 6.3 (sharp distance Perron envelope)

Let $\lambda_{k,D}$ be the Perron root of the extremal distance-reset chain
of depth $D$, and put $x=k\lambda_{k,D}$. Then $x$ is the unique positive
root of

$$
x^D-(k-1)\sum_{j=0}^{D-1}x^j=0
$$

equivalently of $(k-1)\sum_{j=1}^D x^{-j}=1$. For $(k,D)=(2,1)$,
$x=1$ and $\lambda_{2,1}=1/2$. Otherwise $1<x<k$. For every synchronizing
automaton with $k$ letters,

$$
\rho(Q_A)\le\lambda_{k,D_2(A)}.
$$

In particular,

$$
1-\rho(Q_A)
\ge1-\lambda_{k,D_2(A)}
\ge1-\lambda_{k,rt(A)}.
$$

The advance/reset automaton of depth $D$ attains equality. The root
$\lambda_{k,D}$ is strictly increasing in $D$. For fixed $k$ and
$D\to\infty$,

$$
1-\lambda_{k,D}
=\frac{k-1}{k^{D+1}}
\bigl(1+O_k(Dk^{-D})\bigr).
$$

**Proof.** On the extremal chain the Perron equations, normalized by
$v_0=0$ and $v_D=1$, read
$\lambda_{k,D}v_j=(v_{j-1}+(k-1))/k$. With $x=k\lambda_{k,D}$ this is
$v_j=(v_{j-1}+(k-1))/x$, hence
$v_j=(k-1)\sum_{\ell=1}^j x^{-\ell}$. The normalization $v_D=1$ is the
displayed reciprocal equation. Clearing the negative powers gives the
polynomial equation. The reciprocal sum is strictly decreasing in $x>0$,
so the positive root is unique. For $(k,D)=(2,1)$ the root is $1$;
otherwise the reciprocal values at $1$ and $k$ lie strictly above and below
$1$, so $1<x<k$. This selects the Perron root independently of any
subsequent algebraic transformation. Multiplying the polynomial by $x-1$
gives $(k-x)x^D=k-1$. Except in the case $(k,D)=(2,1)$, this
transformation adds the extraneous root $x=1$, which is not the selected
root.

The comparison vector $v_j$ is strictly increasing:
$0=v_0<v_1<\cdots<v_D=1$. Lift it to the pair chain by $V(p)=v_{d(p)}$.
Every letter sends a transient pair to absorption or to a distance at most
$D$, and at least one letter decreases the distance by one. Monotonicity of
$v_j$ therefore gives

$$
(Q_AV)(p)
\le\frac{v_{d(p)-1}+(k-1)v_D}{k}
=\lambda_{k,D}V(p).
$$

Thus $Q_AV\le\lambda_{k,D}V$ with $V>0$. The Collatz--Wielandt bound yields
$\rho(Q_A)\le\lambda_{k,D}$. The argument does not require $Q_A$ to be
irreducible.

The reciprocal equation gains a positive term when $D$ increases, so the
positive root $x$, and therefore $\lambda_{k,D}$, strictly increases. Since
$D_2(A)\le rt(A)$, the reset-threshold comparison follows.

For the asymptotic, fix $k$ and write
$a_D=(k-1)/k^{D+1}$, $f_D(e)=e(1-e)^D$, and
$\varepsilon=1-\lambda_{k,D}$. The selected equation
$(k-x)x^D=k-1$ is $f_D(\varepsilon)=a_D$. For large $D$,
$f_D(a_D)=a_D(1-a_D)^D<a_D$, while
$f_D(2a_D)=2a_D(1-2a_D)^D>a_D$ because $Da_D\to0$. On this window
$f_D$ is strictly increasing. For large $D$, the root $e$ in $(a_D,2a_D)$
gives $x=k(1-e)>1$. Thus $x$ solves the original polynomial, so uniqueness
of its positive root gives $e=\varepsilon$. Substituting this window into
the selected equation gives
$\varepsilon=a_D\bigl(1+O_k(Dk^{-D})\bigr)$.

The sink-containing pair block of the advance/reset automaton of depth $D$
realizes the extremal distance-reset chain exactly, so its Perron root
equals $\lambda_{k,D}$. $\square$

Theorem 5.2 is the case $k=2$ and $D=n-1$. The Černý family has
$D_2(C_n)=n(n-1)/2$, so Theorem 6.3 gives only an exponentially small lower
bound for its gap. The cubic scale of Theorem 4.6 is a separate
computation on that pair chain.

### Theorem 6.4 (common equality mechanism)

Let $A$ be synchronizing on $n\ge2$ states with $k\ge2$ letters and
$D=D_2(A)$. Call a transient pair $p$ tight when the multiset of successor
distances is

$$
\bigl\{d(a(p)):a\in\Sigma\bigr\}
=\{d(p)-1,D,\ldots,D\},
$$

with absorption counted as distance zero. The following are equivalent:

1. $H_2(A)=M_{k,D}$;
2. $\rho(Q_A)=\lambda_{k,D}$;
3. some nonempty set of tight transient pairs is forward closed under
   transient pair transitions.

Forward closure permits absorption and forbids passage to a transient pair
outside the set.

**Proof.** Let $m_j$ be the extremal means of Theorem 6.2, and set
$M(p)=m_{d(p)}$. The distance comparison gives
$M\ge\mathbf1+Q_AM$. Write $\eta=M-\mathbf1-Q_AM\ge0$. The true mean
vector satisfies $h=\mathbf1+Q_Ah$, so

$$
M-h=(I-Q_A)^{-1}\eta=\sum_{t\ge0}Q_A^t\eta.
$$

Every term is nonnegative. Thus a pair attains its distance-layer mean
bound if and only if every transient pair reachable from it has $\eta=0$.
Since $m_j$ is strictly increasing, $\eta(p)=0$ if and only if $p$ is
tight. Therefore $H_2(A)=M_{k,D}$ if and only if some pair of distance $D$
attains $m_D$, if and only if a nonempty forward-closed tight set exists.
Any such set contains a pair of distance $D$: a tight pair has a reset
letter sending it to distance $D$, and that image remains in the set.

Now suppose $\rho(Q_A)=\lambda_{k,D}$. Let $\ell\ne0$ be a nonnegative left
Perron vector. Then
$\ell^T(\lambda_{k,D}V-Q_AV)=0$. The vector in parentheses is nonnegative
and $V>0$, so the support of $\ell$ is contained in the zero set of the
slack, which is exactly the set of tight pairs. The left eigen-equation
propagates that support along every positive transient transition, so the
support is forward closed.

Conversely, on a forward-closed tight set the lifted vector $V$ is an
exact positive eigenvector of eigenvalue $\lambda_{k,D}$ for the restricted
chain. Hence $\rho(Q_A)\ge\lambda_{k,D}$. Theorem 6.3 gives the reverse
inequality. The same closed set attains the mean bound, by the first
paragraph. $\square$

### Example 6.5 (the three-state Černý automaton)

The three-state Černý automaton separates the two envelopes. One has
$D_2(C_3)=3$ and $rt(C_3)=4$. The three transient pairs have distances
$3$, $2$, and $1$, and their transitions realize the extremal distance
chain. The exact values are

$$
H_2(C_3)=14,
\qquad
E[\tau_{\mathrm{sync}}]=16,
\qquad
M_{2,3}=14,
\qquad
M_{2,4}=30.
$$

Thus $H_2(C_3)=M_{2,3}$ and $\rho(Q_{C_3})=\lambda_{2,3}$, while the
reset-word envelope is not attained.

**Proof.** Label the states by $\mathbb Z/3\mathbb Z$, with the Černý
letters of Section 4. The pair distances are
$d(\{0,2\})=1$, $d(\{1,2\})=2$, and $d(\{0,1\})=3$. The letter $b$ absorbs
$\{0,2\}$, and the letter $a$ sends $\{0,2\}$ to $\{0,1\}$. The pair
$\{1,2\}$ moves to distances $1$ and $3$, and the pair $\{0,1\}$ moves to
distances $2$ and $3$. Every pair is therefore tight, and the three pairs
form a forward-closed set. Theorem 6.4 gives both equalities at depth $3$.

The absorption equations are
$h_{\{0,2\}}=1+\frac12 h_{\{0,1\}}$,
$h_{\{1,2\}}=1+\frac12 h_{\{0,2\}}+\frac12 h_{\{0,1\}}$, and
$h_{\{0,1\}}=1+\frac12 h_{\{1,2\}}+\frac12 h_{\{0,1\}}$.
The unique solution is $8$, $12$, and $14$, so $H_2(C_3)=14=M_{2,3}$.
From the full state set, letter $a$ preserves the set and letter $b$ leaves
the pair $\{0,1\}$, whose remaining synchronization mean is $14$. The
global equation therefore gives $E[\tau_{\mathrm{sync}}]=16$. The reset
threshold is $4$, and $M_{2,4}=30$. $\square$

For $n\ge4$, $C_n$ does not attain the distance envelopes. A shortest path
from a pair at distance $D=\binom n2$ uses all $\binom n2$ distinct pairs,
so just one pair has distance $D$. The defect fixes every pair avoiding
$n-1$, including at least one at distance below $D$. Such a pair is not
tight. Irreducibility (Lemma 4.5) rules out a nonempty forward-closed
tight set.

### Theorem 6.6 (reset-word envelope)

Let $A$ be a synchronizing automaton with at least two states over an
alphabet of size $k\ge2$, and let $rt(A)=r\ge1$. Then

$$
H_2(A)
\le E[\tau_{\mathrm{sync}}]
\le\frac{k^{r+1}-k}{k-1}.
$$

**Proof.** Fix a shortest reset word $w$ of length $r$. Its first occurrence
as a contiguous block has completion time $T_w$. Every pair is merged by
then, so $\tau_{\mathrm{sync}}\le T_w$ on the common input stream. Let
$B(w)\subseteq\{1,\ldots,r\}$ be its border lengths, including $r$ itself.
The classical border formula
\cite{guibasOdlyzko1980,guibasOdlyzko1981Overlap} gives
$E[T_w]=\sum_{j\in B(w)}k^j$. Since $B(w)\subseteq\{1,\ldots,r\}$,

$$
H_2(A)\le E[\tau_{\mathrm{sync}}]\le E[T_w]
\le k+k^2+\cdots+k^r
=\frac{k^{r+1}-k}{k-1}.
$$

$\square$

### Corollary 6.7 (global mean bounds)

For every synchronizing automaton on $n$ states,

$$
E[\tau_{\mathrm{sync}}]
\le
\min\bigl\{(n-1)H_2(A),\,M_{k,rt(A)}\bigr\}.
$$

**Proof.** The second term is Theorem 6.6. For the first, start from the
full state set and repeat the following step while more than one state
remains. Choose a pair in the current image and wait until that pair
merges. The conditional expected waiting time is at most $H_2(A)$, because
the future letters are fresh and the current pair is a pair of the original
automaton. Each merge reduces the image size by at least one, so at most
$n-1$ waits occur. $\square$

### Proposition 6.8 (reset-word sharpness)

For every $k\ge2$ and $r\ge1$, there exists a synchronizing automaton with
alphabet size $k$, reset threshold $r$, and

$$
H_2(A)=E[\tau_{\mathrm{sync}}]=\frac{k^{r+1}-k}{k-1}.
$$

**Proof.** Use states $\{0,\ldots,r\}$ with sink $z=r$. Let one letter $a$
advance $i\mapsto i+1$ until $z$, and let each of the other $k-1$ letters
reset every non-sink state to $0$ while fixing $z$. Then $a^r$ is a shortest
reset word. These $k-1$ letters are distinct labels with the same state
action; alphabet size counts labels, not distinct transformations. The pair
$\{0,z\}$ and the full state set synchronize exactly when the random stream
first contains $r$ consecutive copies of $a$. For success probability
$1/k$, the classical run-waiting expectation is

$$
E[T_{a^r}]
=k+k^2+\cdots+k^r
=\frac{k^{r+1}-k}{k-1}.
$$

Thus both inequalities in Theorem 6.6 are sharp for every $k\ge2$. The
sink-containing pair block realizes the extremal distance-reset chain
exactly, so the same automaton attains the distance envelopes of Theorems
6.2 and 6.3, and $D_2=r$. $\square$

### Proposition 6.9 (reset-word equality)

Let $A$ be synchronizing on $n\ge2$ states, with alphabet size $k\ge2$ and
reset threshold $r$. The following are equivalent:

$$
H_2(A)=M_{k,r}
\iff
E[\tau_{\mathrm{sync}}]=M_{k,r}
\iff
\rho(Q_A)=\lambda_{k,r}.
$$

Each condition holds if and only if there exist a letter $a$ and a pair $p$
such that $a^r$ is a shortest reset word and
$\tau_p=T_{a^r}$ almost surely.

**Proof.** If a pair attains $T_{a^r}$ almost surely, then
$H_2(A)=M_{k,r}$, because $a^r$ has every border length. The inequality
$H_2\le E[\tau_{\mathrm{sync}}]\le M_{k,r}$ then forces global equality as
well. Theorem 6.4 and $D_2(A)\le r$ give the spectral equality: the mean
equality forces $D_2(A)=r$ and $\rho(Q_A)=\lambda_{k,r}$.

Conversely, suppose $H_2(A)=M_{k,r}$. Choose a pair $p$ attaining this
value. For any shortest reset word $w$, the coupling gives
$\tau_p\le T_w$ almost surely, so equality throughout
$E[\tau_p]\le E[T_w]\le\sum_{j=1}^r k^j$ forces $w=a^r$ and
$\tau_p=T_{a^r}$ almost surely.

It remains to treat global equality. Suppose
$E[\tau_{\mathrm{sync}}]=M_{k,r}$, and fix a shortest reset word $w$. The
same border comparison forces $w=a^r$ and
$\tau_{\mathrm{sync}}=T_{a^r}$ almost surely. Every finite word has positive
probability, so no word avoiding $a^r$ is a reset word. Let
$L=\{u\in\Sigma^*:a^r\text{ is not a factor of }u\}$. Suppose every pair
could be merged by some word in $L$. Starting from the full state set,
apply a separator letter $b\ne a$. If the image still has two or more
states, choose a pair in that image and apply a word in $L$ merging it.
Repeat until the image is a singleton; each stage strictly reduces its
size. The separators prevent occurrences of $a^r$ across the boundaries
of the words in $L$. The constructed reset word therefore lies in $L$,
a contradiction.
Hence some pair is merged by no word in $L$. Since $a^r$ itself is a reset
word, that pair satisfies $\tau_p=T_{a^r}$ almost surely, and therefore
$H_2(A)=M_{k,r}$.

Finally, if $\rho(Q_A)=\lambda_{k,r}$, then
$\lambda_{k,D_2(A)}\ge\rho(Q_A)=\lambda_{k,r}$. Strict monotonicity of
$\lambda_{k,D}$ and $D_2(A)\le r$ force $D_2(A)=r$ and
$\rho(Q_A)=\lambda_{k,D_2(A)}$. Theorem 6.4 yields
$H_2(A)=M_{k,r}$. $\square$

## 7. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite) provides Lean sources, a statement map, and replay instructions under `experiments/paper26/`. The formalization covers selected finite and algebraic steps; the stochastic comparisons and spectral asymptotics are proved in the text. Exact finite controls include all labelled binary automata on two or three states and 18 advance/reset instances.

## 8. Conclusion

Pair-merging distance yields sharp stochastic bounds without fixing a
reset word. Equality occurs when a forward-closed family of pairs realizes
the extremal distance-reset chain. The case $C_3$ shows that this can hold
even when waiting for a shortest reset word is strictly slower.

## Appendix A: Explicit Černý second-order refinement

### Theorem A.1 (Second-order Černý refinement)

As $n\to\infty$,

$$
1-\rho_n=\frac{\pi^2}{8n^3}
\left[1+\frac{3}{2n}
+\left(\frac32+\frac{\pi^2}{24}\right)\frac1{n^2}
+O(n^{-3})\right].
$$

Consequently,

$$
(1-\rho_n)H_2(C_n)=\frac{\pi^2}{8}
\left[1+\left(\frac{\pi^2}{24}-\frac34\right)\frac1{n^2}
+O(n^{-3})\right].
$$

In particular, the relative $n^{-1}$ coefficient vanishes and

$$
\gamma_1=0,
\qquad
\gamma_2=\frac{\pi^2}{24}-\frac34.
$$


### A.1 Uniform Feshbach estimate

Let $\theta=\pi/(2n-1)$, $\rho_0=\cos\theta$, and write the symmetrized
two-channel pencil in the eigenbasis of the unperturbed operator as
$H(\varepsilon)=a(\varepsilon)\Lambda+b(\varepsilon)\widetilde D$, where

$$
\begin{gathered}
f_m(\varepsilon)=\frac{1+\varepsilon}{2}
\left(\frac{1+\varepsilon}{1-\varepsilon}\right)^m,\\
A=f_{(n-2)/2},\qquad B=f_{(n-1)/2},\qquad
a=A+B,\qquad b=\frac{B-A}{2}.
\end{gathered}
$$

For completeness, split the matrix of Lemma 4.3 as $R_0=R_a+R_b$,
where $R_a[d,n-d]=1$ and $R_b[d,n-1-d]=1$ on their respective index
ranges, and put $D=R_b-R_a$. If $U$ is the orthonormal sine eigenbasis from
Lemma 4.4, then

$$
\Lambda=U^T(R_0/2)U=\operatorname{diag}(\lambda_1,\ldots,\lambda_{n-1}),
\qquad \widetilde D=U^TDU.
$$

These definitions give the displayed two-channel pencil exactly. They also
fix the later notation
$g_k=\rho_0-\lambda_k$ and
$v=(\widetilde D_{21},\ldots,\widetilde D_{n-1,1})^T$.

For the explicit constants $N_3=64$ and $c_0=4$, and for
$n\ge N_3$ and $0\le\varepsilon\le c_0n^{-3}$, Taylor's theorem gives

$$
\begin{aligned}
a&=1+a_1\varepsilon+a_2\varepsilon^2+r_a,
&|r_a|&\le8n^3\varepsilon^3,\\
b&=b_1\varepsilon+b_2\varepsilon^2+r_b,
&|r_b|&\le8n^2\varepsilon^3,
\end{aligned}
$$

with

$$
a_1=n-\frac12,\qquad a_2=\frac{2n^2-2n-1}{4},
\qquad b_1=\frac14,\qquad b_2=\frac{2n-1}{8}.
$$

Here are uniform derivative estimates giving these Taylor bounds. Set
$L_m=\log f_m$. Since $\varepsilon\le1/65536$ and $m\le(n-1)/2$,

$$
\begin{aligned}
L_m'&=\frac1{1+\varepsilon}+\frac{2m}{1-\varepsilon^2},\\
L_m''&=-\frac1{(1+\varepsilon)^2}
       +\frac{4m\varepsilon}{(1-\varepsilon^2)^2},\\
L_m'''&=\frac2{(1+\varepsilon)^3}
       +\frac{4m(1+3\varepsilon^2)}{(1-\varepsilon^2)^3}.
\end{aligned}
$$

Moreover, $\log(2f_m)\le\varepsilon+(n-1)\varepsilon/(1-\varepsilon)<0.001$.
Substitution in the displayed derivatives gives
$f_m\le0.501$, $|L_m'|\le1.001n$, $|L_m''|\le2$, and
$|L_m'''|\le2.01n$. Hence
$f_m'''=f_m[(L_m')^3+3L_m'L_m''+L_m''']$ implies
$|f_m'''|\le2n^3$, more than sufficient for the stated bound on $r_a$.
For the odd channel put
$q=((1+\varepsilon)/(1-\varepsilon))^{1/2}$, so $b=A(q-1)/2$.
The same interval gives
$|q-1|\le2\varepsilon$, $|q'|\le2$, $|q''|\le4$, $|q'''|\le16$,
and $|A'|\le n$, $|A''|\le2n^2$, $|A'''|\le2n^3$.
Leibniz's rule therefore yields

$$
|b'''|\le\frac12\bigl(4n^3\varepsilon+12n^2+12n+16(0.501)\bigr)
\le48n^2.
$$

Taylor's remainder is at most $\sup|b'''|\varepsilon^3/6$.
We shall also use $|a-1|\le2n\varepsilon$ and $|b|\le\varepsilon$,
which follow from $a(0)=1$, $b(0)=0$, and the same first-derivative bounds.

### A.2 Lower-block control

The mode gaps satisfy

$$
g_k=\rho_0-\lambda_k,\qquad
g_k\ge4n^{-2}\quad(k\ge2),
$$

Indeed, even modes have $g_k=\cos\theta+\cos(k\theta)\ge1/2$.
For odd $k\ge3$,

$$
g_k\ge\cos\theta-\cos(3\theta)
=2\sin(2\theta)\sin\theta
\ge\frac{16\theta^2}{\pi^2}
=\frac{16}{(2n-1)^2}\ge\frac4{n^2}.
$$

Put $G=\operatorname{diag}(g_k)_{k\ge2}$; then $\|G^{-1}\|\le n^2/4$.
The Perron-row coupling is controlled by the following norm estimate.

### Lemma A.2 (Perron-row norm)

Let $\widehat u_1=u_1/\|u_1\|$ and
$v=(\widetilde D_{21},\ldots,\widetilde D_{n-1,1})^T$. Then

$$
\|D\widehat u_1\|^2
=4\sin^2\theta\,\frac{2n-3}{2n-1},
\qquad
\|v\|^2\le\|D\widehat u_1\|^2.
$$

Consequently, uniformly for $n\ge64$,

$$
v^TG^{-1}v\le n^2\theta^2\le3.
$$

**Proof.** Write $L=2n-1$, so $\theta=\pi/L$ and
$u_1(d)=\sin(2d\theta)$ for $1\le d\le n-1$. The reflection matrices act by
$(R_au_1)(d)=u_1(n-d)$ and, for $d\le n-2$,
$(R_bu_1)(d)=u_1(n-1-d)$, while the last row of $R_b$ vanishes. The
elementary evaluations
$u_1(n-d)=\sin((2d-1)\theta)$ and
$u_1(n-1-d)=\sin((2d+1)\theta)$ therefore give, on every row,

$$
(Du_1)(d)
=\sin((2d+1)\theta)-\sin((2d-1)\theta)
=2\sin\theta\cos(2d\theta).
$$

The finite sine identity of Lemma 4.4 gives $\|u_1\|^2=L/4$. It remains
only to evaluate the cosine sum. The geometric sum yields

$$
\sum_{d=1}^{n-1}\cos(4d\theta)=-\frac12,
$$

because $2(n-1)\theta=\pi-\theta$ and $2n\theta=\pi+\theta$. Hence

$$
\sum_{d=1}^{n-1}\cos^2(2d\theta)
=\frac{n-1}2-\frac14
=\frac{2n-3}4,
$$

and

$$
\|Du_1\|^2
=4\sin^2\theta\cdot\frac{2n-3}4
=\sin^2\theta\,(2n-3).
$$

Dividing by $\|u_1\|^2$ gives the displayed formula for
$\|D\widehat u_1\|^2$. The vector $v$ is the tail of the orthonormal
expansion of $D\widehat u_1$, so $\|v\|^2\le\|D\widehat u_1\|^2$.

Since $\sin\theta\le\theta$ and $(2n-3)/(2n-1)\le1$,

$$
\|v\|^2\le4\theta^2.
$$

The gap bound then gives
$v^TG^{-1}v\le\|G^{-1}\|\|v\|^2\le n^2\theta^2$.
For $n\ge64$ one has $n/(2n-1)\le64/127$, hence
$n\theta\le\pi\cdot64/127$ and $n^2\theta^2<3$. Finally,
$\|\widetilde D\|=\|D\|\le2$ by orthogonal invariance. $\square$


Relative to the Perron mode, the exact block decomposition is

$$
H(\varepsilon)=
\begin{pmatrix}
a\rho_0+b\widetilde D_{11} & bv^T\\
bv & a\Lambda_\perp+b\widetilde D_\perp
\end{pmatrix}.
$$

For $\lambda=\lambda_{\max}(H(\varepsilon))$, define the lower Schur block

$$
K(\lambda,\varepsilon)
=\lambda I-\bigl(a\Lambda_\perp+b\widetilde D_\perp\bigr).
$$

The row formula in Lemma A.2 gives
$\widetilde D_{11}=-2\sin^2\theta/((2n-1)\cos\theta)$, using
$\sum_{d=1}^{n-1}\sin(4d\theta)=-\tfrac12\tan\theta$. Thus
$n^3|\widetilde D_{11}|\le2\pi^2(64/127)^3/0.99<3$.
Since $a>0$, Weyl's inequality gives
$|\lambda-a\rho_0|\le |b|\|\widetilde D\|\le2\varepsilon$.
Writing $K=G^{1/2}(I+E)G^{1/2}$ gives exactly

$$
E=(a-1)I+(\lambda-a\rho_0)G^{-1}
-bG^{-1/2}\widetilde D_\perp G^{-1/2},
$$

Using $\|\widetilde D_\perp\|\le2$ and $\|G^{-1}\|\le n^2/4$,

$$
\begin{aligned}
\|E\|
&\le |a-1|+|\lambda-a\rho_0|\|G^{-1}\|
   +|b|\|G^{-1/2}\widetilde D_\perp G^{-1/2}\|\\
&\le2n\varepsilon+2\varepsilon\frac{n^2}{4}
             +\varepsilon\frac{2n^2}{4}\\
&=2n\varepsilon+n^2\varepsilon
\le\frac8{n^2}+\frac4n<\frac12.
\end{aligned}
$$

Thus $K$ is invertible over the complete window, before the pencil root is
specialized, and $\|(I+E)^{-1}\|\le2$. Lemma A.2 therefore gives

$$
v^TK^{-1}v
\le2\,v^TG^{-1}v
\le6.
$$

### A.3 Remainder and coefficient assembly

The Perron eigenvector has nonzero first coordinate: otherwise its remaining
coordinates would give a nonzero vector in $\ker K$. Taking the Schur
complement therefore gives the exact identity

$$
\lambda=a\rho_0+b\widetilde D_{11}+b^2v^TK^{-1}v.
$$

Consequently

$$
\lambda=\rho_0+\mu_0\varepsilon+a_2\rho_0\varepsilon^2+R(n,\varepsilon),
$$

where

$$
\mu_0=a_1\rho_0+b_1\widetilde D_{11}
$$

and

$$
|R(n,\varepsilon)|\le8n^3\varepsilon^3+7\varepsilon^2.
$$

In detail, the remainder after extracting the displayed linear and
quadratic terms is

$$
R=\rho_0 r_a+\widetilde D_{11}(b_2\varepsilon^2+r_b)
+b^2v^TK^{-1}v.
$$

The first term is at most $8n^3\varepsilon^3$. The diagonal estimates
$|\widetilde D_{11}|\le3n^{-3}$ and $b_2=(2n-1)/8$ give
$|\widetilde D_{11}b_2\varepsilon^2|\le\varepsilon^2/n^2$. The bound
$|r_b|\le8n^2\varepsilon^3$ gives
$|\widetilde D_{11}r_b|\le24\varepsilon^3/n$. Finally,
$|b|\le\varepsilon$ and $v^TK^{-1}v\le6$ give
$b^2v^TK^{-1}v\le6\varepsilon^2$. Adding these contributions and using
$n\ge64$ yields the claimed remainder.

### A.4 Root window and the coefficient

Set $\delta=1-\rho_0$. The preceding bounds give

$$
\mu_0\ge0.99(n-1/2)-\frac{3}{4n^3}\ge0.95n.
$$

Put

$$
\varepsilon_b=\frac{2\delta}{\mu_0}.
$$

Since $2(1-\rho_0)\le\theta^2$,

$$
\varepsilon_b\le\frac{\pi^2}{0.95n(2n-1)^2}<4n^{-3}.
$$

The remainder bound on this already established window gives

$$
|R(n,\varepsilon_b)|
\le8n^3(4n^{-3})^3+7(4n^{-3})^2
\le624n^{-6}
<\frac{\theta^2}{6}\le\frac{1-\rho_0}{2}.
$$

Here $\theta^2/6>\pi^2/(24n^2)$ and
$1-\cos\theta\ge\theta^2/2-\theta^4/24\ge\theta^2/3$ for $n\ge64$.

The quadratic coefficient $a_2\rho_0$ is positive, so
$\lambda_{\max}(H(\varepsilon_b))\ge1+\delta-|R(n,\varepsilon_b)|>1$.
Since the original symmetrized
matrix $S_n(z)$ is entrywise nonnegative with every nonzero entry strictly
increasing for $z\in(1,2)$, its Perron eigenvalue is strictly increasing.
Hence its unique root lies in the stated window.
At that root the coefficient expansions are

$$
\mu_0=n-\frac12-\frac{\pi^2}{8n}-\frac{\pi^2}{16n^2}+O(n^{-3}),
\qquad
a_2\rho_0=\frac{n^2}2+O(n),
$$

and the root equation gives

$$
\varepsilon_*=\frac{\delta}{\mu_0}
-\frac{a_2\rho_0\,\delta^2}{\mu_0^3}+O(n^{-7}).
$$

The coupling and the third-order Taylor remainder contribute only
$O(n^{-7})$ to the root, which is absorbed by the displayed error.
Substitution, followed by the elementary expansion of $\rho_0$ and by
$1-\rho_n=\varepsilon_*/(1+\varepsilon_*)$, yields

$$
1-\rho_n=\frac{\pi^2}{8n^3}
\left[1+\frac{3}{2n}
+\frac{3/2+\pi^2/24}{n^2}+O(n^{-3})\right],
$$

and, using Theorem 4.2,

$$
(1-\rho_n)H_2(C_n)
=\frac{\pi^2}{8}
\left[1+\frac{\pi^2/24-3/4}{n^2}+O(n^{-3})\right].
$$

The relative $n^{-2}$ coefficient separates into

$$
\gamma_2^{\mathrm{linear}}=\frac{5\pi^2}{48}-\frac34,
\qquad
\Delta\gamma_2^{\mathrm{curvature}}=-\frac{\pi^2}{16}.
$$

Therefore

$$
\gamma_2=\frac{\pi^2}{24}-\frac34.
$$

The estimates are uniform for $n\ge64$, proving Theorem A.1.
