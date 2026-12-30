---
header-includes:
  - \hyphenation{Positive}
---

# Prime Instability Depth and Near-Fibonacci Rigidity in the Positive Farey Tree

**WuJun Chen**

Independent Researcher

## Abstract

For a prime $p$, let $\kappa(p)$ be the first positive Farey depth
at which a coordinate is divisible by $p$. This is the first cutoff at
which reduction fails to preserve the labelled defect graph of Paper
XXII. A positive-walk comparison gives $\kappa(p)=\Theta(\log p)$
uniformly over primes. For any specified $D(X)=o(\log X)$ and every
$\delta>0$, only $O_{D,\delta}(X^\delta)$ primes $p\le X$ lie within
$D(X)$ of the Fibonacci lower bound $k_F(p)$.
We also bound the sum of the $m$th powers of the distinct primes bad at
a given cutoff by a Farey coordinate moment. Integer comparisons at
orders 12 and 28 give power-saving counts in two fixed relative windows.
In particular, $\kappa(p)-k_F(p)=\Theta(\log p)$ on a set of relative
natural density one among the primes.

**Keywords:** Farey tree; Stern sequence; finite-field reduction;
prime divisors; Fibonacci bounds; continued fractions

## 1. Introduction

The maximum coordinate in a Farey layer gives a sufficient condition
for a prime to preserve a finite reduction. It does not say how many
primes up to that maximum already change the reduction. For the defect
graphs of Paper XXII [1], this question is exactly one of first
divisibility in the positive Farey tree.

Two estimates address different windows above the earliest possible
depth. A bound on the growth of runs forces a word near the Fibonacci
maximum to be almost alternating. Counting these words gives a subpower
bound in sublogarithmic windows. For fixed relative windows we instead
bound the total weight of the distinct primes that divide some coordinate
at a prescribed cutoff. A finite moment matrix gives exact comparisons
for this weight. This second argument also shows that the fraction of
bad primes below the largest coordinate tends to zero exponentially
with the cutoff.

## 2. Farey Depth and the Stability Criterion

Use the positive Farey tree rooted at $(1,1)$, with recursion
\[
L(a,b)=(a,a+b),\qquad R(a,b)=(a+b,b).
\]
Every positive coprime pair occurs exactly once in this tree. In the usual
Farey-tree picture, $(1,1)$ is the common first positive node reached from
the boundary roots $(1,0)$ and $(0,1)$; we assign it depth $1$, so a node
reached by $t$ further $L/R$ moves has Farey depth $1+t$. With the canonical
finite regular continued-fraction convention (the final partial quotient is
at least two when there is a choice), this depth equals the sum of the
partial quotients of $a/b$. This follows from the Euclidean parent rule:
each subtraction of the smaller coordinate from the larger lowers the
digit sum by one until reaching $(1,1)$, which has digit sum one.

For a prime $p$, define
\[
\kappa(p)=\min\{k\ge1:p\mid a\text{ or }p\mid b
  \text{ for some positive coprime }(a,b)\text{ at depth }k\}.
\]
The minimum exists, for example by the Euclidean construction applied to a
pair with coordinate $p$. If $F_0=0,F_1=1$, put
\[
k_F(p)=\min\{k\ge1:F_{k+1}\ge p\},\qquad
\Delta(p)=\kappa(p)-k_F(p).
\]
At depth $k$, the smaller and larger coordinates are at most $F_k$ and
$F_{k+1}$, respectively. The induction starts at $(1,1)$: the next
smaller coordinate is inherited, and the next larger one is the sum.
Alternating words attain the bounds by retaining the larger coordinate
at each step. Hence $k_F(p)\le\kappa(p)$, and Binet's formula gives
$k_F(p)=\log_\varphi p+O(1)$ for $\varphi=(1+\sqrt5)/2$.

For $K=\mathbb Q$ or $\mathbb F_p$, let $\mathcal G_{\le k}^{(K)}$
be the labelled graph of reachable defect states of size at most $k$.
It keeps transitions with both endpoints in this range. A state is a set
of finite cusps, initially empty, and its size is its deficit. Each step adjoins
$\infty$, applies one of $S_0(x)=-1/x$, $R_0(x)=-1/(x+1)$, or
$R_0^{-1}$, and deletes $\infty$. Reduction uses primitive integer
representatives for rational cusps and keeps their finite images.

**Theorem 2.1 (Stability and first passage).** For every $k\ge1$,
reduction induces a
deficit-preserving labelled graph isomorphism
\[
\mathcal G_{\le k}^{(\mathbb Q)}\xrightarrow{\ \cong\ }
\mathcal G_{\le k}^{(\mathbb F_p)}
\]
if and only if $k<\kappa(p)$. Also,
\[
\kappa(p)=1+d^+_{\{\bar L,\bar R\}}([1:1],\{[1:0],[0:1]\}).
\tag{2.1}
\]
The distance on the right counts only positive Farey letters, not
the moves $S_0,R_0,R_0^{-1}$ of the defect graph.

**Proof.** Theorem 5 of [1] gives the graph criterion in terms of the
cumulative bad-prime set $\mathscr B_k$. Its positive-coordinate
description uses the registry
$V_{k+1}$, indexed from the boundary seeds; positive nodes reached by $t$
moves from $(1,1)$ have depth $1+t$ in this note. Thus
$p\in\mathscr B_k$ exactly when $\kappa(p)\le k$. A positive word sends
$(1,1)$ to a pair with a coordinate divisible by $p$ precisely when its
projective reduction is an axis. The first such word has length
$\kappa(p)-1$. $\square$

In what follows, $\mathscr B_k=\{p:\ p\text{ prime},\ \kappa(p)\le k\}$.
By the Fibonacci bound, this set contains no prime above $F_{k+1}$.

## 3. Logarithmic Depth from Expansion

**Theorem 3.1 (Uniform logarithmic depth).** Uniformly over primes,
$\kappa(p)=\Theta(\log p)$.

**Proof.** Let $U,V$ be the permutation operators on functions on
$\mathbb P^1(\mathbb F_p)$ induced by $\bar L,\bar R$, and consider
the walk operator
\[
P=\frac{I+U+V}{3}.
\]
The identity step is used only in this proof; it will be deleted from the
resulting positive word. Set
\[
T=\frac{U+U^*+V+V^*}{4}.
\]
The integer shears $L,R$ and their inverses generate
$\mathrm{SL}_2(\mathbb Z)$ by elementary row operations. The
Bourgain--Gamburd expansion theorem [2] gives a uniform spectral gap
for their reductions in the regular
representation of $\mathrm{SL}_2(\mathbb F_p)$. The projective permutation
representation is a subrepresentation of the regular one, by pulling
functions back along the transitive orbit map. Thus the same
Dirichlet-form lower bound applies on the projective line: for some
$\gamma>0$ independent of all sufficiently large primes,
\[
\langle(I-T)f,f\rangle\ge\gamma\|f\|_2^2
\quad (f\perp\mathbf1).
\]

Use counting-measure $\ell^2$ on the projective line. For any two unitary
operators $U,V$, direct expansion gives
\[
9(\|f\|_2^2-\|Pf\|_2^2)=
  \|f-Uf\|_2^2+\|Uf-Vf\|_2^2+\|Vf-f\|_2^2.
\]
The first and third terms on the right sum to
$4\langle(I-T)f,f\rangle$, so
$\|Pf\|_2^2\le(1-4\gamma/9)\|f\|_2^2$ on the mean-zero subspace.
The same calculation applies to $P^*$, and the contraction factor
$\rho<1$ is independent of $p$. The initial point mass minus uniform has
counting-measure $L^2$ norm $\sqrt{1-1/(p+1)}<1$; hence after $t$ steps
the distribution differs from uniform in $L^2$ by at most $\rho^t$.

The projective line has $p+1$ points. Once $\rho^t<1/(p+1)$, the
probability of being at any prescribed point is strictly positive: its
uniform mass is $1/(p+1)$, and the pointwise error is bounded by the
$L^2$ error. In particular the walk from $[1:1]$ reaches an axis. A
positive-probability trajectory is a word in $I,L,R$; deleting the identity
steps leaves a positive $L,R$ word of no greater length. Thus
$d^+_{\{\bar L,\bar R\}}([1:1],\{[1:0],[0:1]\})=O(\log p)$.
Finitely many small primes are absorbed by enlarging the implied constant.
The Fibonacci envelope gives $k_F(p)\le\kappa(p)$ and
$k_F(p)=\log_\varphi p+O(1)$, so $\kappa(p)=\Theta(\log p)$. $\square$

Fixed-denominator continued fractions give a related approach, as in
the work of Aistleitner, Borda, and Hauke [3]. Shkredov [4, Corollary 1]
states a bounded-digit result for prime denominators, and Zhang
[5, Theorem 1.2] states such a result for all denominators. Either
preprint result gives an expansion of denominator exactly $p$ with
digit sum $O(\log p)$, and hence $\kappa(p)=O(\log p)$.
The expansion proof above does not require either result.

## 4. Rigidity near the Fibonacci Envelope

Paulin [6] studies the largest entries of Stern rows through alternating
binary expansions and continuants. Here we bound the growth cost of
repeated letters and then count primes through their shortest witnesses.

Let $b(w)$ count adjacent equal-letter pairs in a positive word $w$.
Set $c=\log(\varphi^2/(1+\sqrt2))>0$.

**Lemma 4.1 (Whole-run bound).** For $t=|w|$ and $(a_w,b_w)=w(1,1)$,
\[
\max(a_w,b_w)\le\sqrt2\,\varphi^t e^{-c b(w)}.
\tag{4.1}
\]

**Proof.** The largest singular value of the shear with off-diagonal
entry $r$ gives
\[
\|L^r\|_2=\|R^r\|_2=\frac{r+\sqrt{r^2+4}}2.
\]
The log of this norm is $f(r)=\operatorname{arsinh}(r/2)$,
strictly concave for $r>0$. For every integer $r\ge1$ it satisfies
$f(r)\le f(1)+(r-1)(f(2)-f(1))=r\log\varphi-c(r-1)$:
the cases $r=1,2$ are equalities, and for $r>2$ the secant slope from
$1$ is at most the slope from $1$ to $2$. Decompose the word into maximal
constant-letter runs of lengths $r_i$. Submultiplicativity gives the
result because $\sum_i(r_i-1)=b(w)$ and $\|(1,1)\|_2=\sqrt2$. $\square$

**Theorem 4.2 (Sublogarithmic excess windows).** Let $D(X)\ge0$ satisfy
$D(X)=o(\log X)$. For every $\delta>0$,
\[
\#\{p\le X:\Delta(p)\le D(X)\}=O_{D,\delta}(X^\delta).
\]
For a fixed window $D\ge0$, the count is $O_D((\log X)^{C_D})$ for some
$C_D$.

**Proof.** For a shortest witness $w$ for $p$, its length is
$t=\kappa(p)-1$. Since $p\le\max(a_w,b_w)$ and
$k_F(p)=\log_\varphi p+O(1)$, the whole-run bound gives
\[
b(w)\le \frac{\log\varphi}{c}\Delta(p)+O(1).
\]
For the specified primes, all witness lengths are at most an integer
$N=O(\log X+D(X)+1)$ and the repeat count is at most an integer
$J=O(D(X)+1)$. A nonempty word is determined by its first letter and
the set of positions where the next letter agrees with the current one.
Thus, across all lengths at most $N$, the number of candidates is at most
\[
2\sum_{j=0}^{J}\sum_{t=1}^{N}\binom{t-1}{j}
=2\sum_{j=0}^{J}\binom{N}{j+1}.
\]
Each candidate contributes $O(N+1)$ distinct prime divisors of its two
coordinates, since their sizes are at most $\sqrt2\,\varphi^N$.
For a fixed $D$, the displayed sum is polynomial in $N$. For
$D(X)=o(\log X)$ we can choose $N\asymp\log X$ and have $J+1=o(N)$.
The binomial bound $\binom{N}{j}\le(eN/j)^j$ shows that the log of the
candidate count plus one is $O((J+1)\log(eN/(J+1)))=o(N)$.
The $O(N+1)$ factor does not affect the subpower bound. $\square$

### 4.1. Relative windows from run counts

For fixed
$\varepsilon>0$, set $\alpha=1+\varepsilon$ and
\[
q_\varepsilon=\frac{\varepsilon\log\varphi}{c(1+\varepsilon)}.
\]
If $\kappa(p)\le\alpha\log_\varphi p$, then the same norm estimate gives
$b(w)\le q_\varepsilon t+O(1)$ for a shortest witness of length $t$.
When $q_\varepsilon<1/2$, the number of such length-$t$ words is
$O_\varepsilon(\exp(tH(q_\varepsilon)))$, where
$H(q)=-q\log q-(1-q)\log(1-q)$. Indeed, weighting the binomial sum
with $z^j$ for $z=q_\varepsilon/(1-q_\varepsilon)<1$ bounds its
cutoff at $q_\varepsilon t+O(1)$ by
$O_\varepsilon(z^{-q_\varepsilon t}(1+z)^{t-1})$. Summing over
$t\le\alpha\log_\varphi X$ and counting the prime divisors of candidate
coordinates gives
\[
O_\varepsilon\!\left(X^{\alpha H(q_\varepsilon)/\log\varphi}\log X\right).
\]
At $\alpha=1.01$, the exponent before the logarithmic factor is about
$0.469327$. The moment argument below gives a smaller exponent at that
window and gives a power saving over a wider window.

## 5. Weighted Bounds on Bad Primes

At word length $t$, the Farey pairs are consecutive Stern values
$(s(j),s(j+1))$ for $2^t\le j<2^{t+1}$: the two moves correspond to
$j\mapsto 2j$ and $j\mapsto 2j+1$ in the Stern recursion. Stanley [7]
develops recurrences for Stern power sums, including mixed moments of
consecutive entries. The logarithmic limit law in [8] concerns the
distribution of individual Stern values. We use the moments instead
to count distinct prime divisors of a whole layer.

For integer $m\ge1$, define
\[
S_{m,i}(t)=\sum_{|w|=t}a_w^{m-i}b_w^i,\qquad 0\le i\le m.
\]
Expanding the contributions of $(a_w,a_w+b_w)$ and $(a_w+b_w,b_w)$
gives $S_m(t+1)=M_mS_m(t)$, with $S_m(0)=\mathbf1$ and
\[
(M_m)_{ij}
=\mathbf1_{j\le i}\binom{i}{j}
+\mathbf1_{j\ge i}\binom{m-i}{j-i},
\tag{5.1}
\]
where each term is omitted when its indicator vanishes.

**Theorem 5.1 (Weighted bad-prime bound).** If $v$ is strictly positive
and $M_m v\le B_m v$ coordinatewise, there is a constant $C_{m,v}$
such that for every $k\ge1$,
\[
\sum_{p\in\mathscr B_k}p^m\le C_{m,v} B_m^{k-1}.
\tag{5.2}
\]
In particular, for $\alpha>0$ and $\beta=\alpha\log B_m/\log\varphi-m>0$,
\[
\#\{p\le X:\kappa(p)\le\alpha\log_\varphi p\}
=O_{m,v,\alpha}(X^\beta).
\]

**Proof.** Scale $v$ so that $\mathbf1\le v$. Nonnegativity gives
$S_m(t)\le B_m^t v$, so the sum of the $m$th powers of both coordinates
over all length-$t$ words is at most $(v_0+v_m)B_m^t$.

For every $p\in\mathscr B_k$ there is a witness of depth at most $k$.
Repeatedly apply the letter that leaves its divisible coordinate unchanged
to extend the word to length $k-1$. Thus every such prime divides a
coordinate on that level. For any positive integer $n$,
$\sum_{p\mid n}p^m\le n^m$, with distinct primes in the sum: it is
trivial for zero or one prime factor, and for two or more, the sum of
the factors $p^m\ge2$ is at most their product by repeated use of
$x+y\le xy$ for $x,y\ge2$. The product divides $n^m$. Summing this
inequality over the coordinates on level $k$ proves the weighted bound.

On $Y\le p<2Y$, use $k=\lfloor\alpha\log_\varphi(2Y)\rfloor$.
For sufficiently large $Y$ this is at least one, and every prime
counted in the interval belongs to $\mathscr B_k$. Its weight is at
least $Y^m$, so the interval count is $O_{m,v,\alpha}(Y^\beta)$.
Summing over dyadic intervals gives $O_{m,v,\alpha}(X^\beta)$ when
$\beta>0$. $\square$

### 5.1. Exact comparisons

For $(m,B_m)=(12,401)$ and $(28,742743)$, the positive vector
$v=M_m^{12}\mathbf1$ satisfies $M_m v\le B_m v$. These two matrix
comparisons are checked by exact integer arithmetic. The same certificate
verifies
\[
401^{104}500^{1296}<809^{1296},
\qquad
742743^{101}500^{2838}<809^{2838}.
\]
Because $809/500<\varphi$, these comparisons certify the two upper
exponents without floating-point calculations. The corresponding
$\beta$ are positive: for $m=12,28$ respectively,
$\varphi^{12}=144\varphi+89<401$ and
$\varphi^{28}=317811\varphi+196418<742743$, using $\varphi<5/3$.

**Corollary 5.2 (Relative windows and density-one excess).** One has
\[
\begin{aligned}
\#\{p\le X:\kappa(p)\le1.04\log_\varphi p\}&=O(X^{0.96}),\\
\#\{p\le X:\kappa(p)\le1.01\log_\varphi p\}&=O(X^{0.38}).
\end{aligned}
\tag{5.3}
\]
Moreover, $\Delta(p)=\Theta(\log p)$ on a set of relative natural
density one among the primes.

**Proof.** Apply Theorem 5.1 with the two comparisons above.
By the prime number theorem the first exceptional set in (5.3) has relative
natural density zero among the primes. On its complement,
$\Delta(p)>0.04\log_\varphi p-O(1)$, while Theorem 3.1 gives
$\Delta(p)=O(\log p)$. $\square$

**Corollary 5.3 (Exponential sparsity at fixed depth).**
Under the comparison hypothesis of Theorem 5.1,
\[
|\mathscr B_k|
\le \big((m+1)C_{m,v}\big)^{1/(m+1)}B_m^{(k-1)/(m+1)}.
\]
In particular, $|\mathscr B_k|=O(401^{k/13})$ and, as $k\to\infty$,
\[
\frac{|\mathscr B_k|}{\pi(F_{k+1})}
=O\!\left(k\left(\frac{401^{1/13}}{\varphi}\right)^k\right).
\tag{5.4}
\]

**Proof.** Write $b_k=|\mathscr B_k|$. The $j$th smallest prime in
$\mathscr B_k$ is at least $j+1$, so
\[
\sum_{p\in\mathscr B_k}p^m\ge \sum_{j=1}^{b_k}j^m
\ge \int_0^{b_k}x^m\,dx=\frac{b_k^{m+1}}{m+1}.
\]
Apply Theorem 5.1 and use $(m,B_m)=(12,401)$ for the stated growth bound.
Binet's formula and the prime number theorem give
$\pi(F_{k+1})=\Theta(\varphi^k/k)$. The certificate above gives
$401<\varphi^{1296/104}<\varphi^{13}$, so the ratio bound tends to zero
exponentially up to the factor $k$. $\square$

## 6. Exact Denominators and Multiples

At the Fibonacci floor $k=k_F(p)$, a depth-$k$ coordinate is at most
$F_{k+1}$. Since $F_k<p$ and $F_{k+1}=F_k+F_{k-1}<2p$, any coordinate
divisible by $p$ at that depth must equal $p$, not a larger multiple.
Thus $\Delta(p)=0$ exactly when $p$ occurs as a coordinate of a primitive
Farey pair with continued-fraction digit sum $k_F(p)$. The bottom layer
is an exact-denominator continuant question. It contains the Fibonacci
primes, but is not restricted to them: for example, the finite census
contains $199999$ with $\kappa(199999)=k_F(199999)=27$.

For $n\ge2$, let $h(n)$ be the minimum sum of finite regular
continued-fraction digits of $n/a$ over $1\le a<n$ with $(a,n)=1$.
This is the minimum Farey depth of a primitive pair with maximum
coordinate $n$. At a first divisibility witness, the divisible coordinate
must be the newly created larger coordinate: one inherited from the
parent would have appeared earlier. Consequently
\[
\kappa(p)=\min_{m\ge1}h(mp).
\tag{6.1}
\]
The census gives $\kappa(p)=h(p)$ for $p\le200000$. The all-prime equality
would require ruling out a smaller digit sum at any positive multiple
of $p$; a bound $h(p)=O(\log p)$ alone does not do so.

## 7. Exact Finite Census

The census in `results/farey-prime-depth-through-200000.csv` covers all
17,984 primes $p\le200000$. To compute it, the program traverses the
$R$-rooted half-tree through depth 28. It factors the recorded maximum
coordinates, which are bounded by $F_{29}=514229$. The cumulative
excess counts are:

| Prime cutoff | $\Delta=0$ | $\Delta=1$ | $\Delta=2$ |
| ---: | ---: | ---: | ---: |
| 100 | 23 | 2 | 0 |
| 1,000 | 101 | 67 | 0 |
| 10,000 | 445 | 778 | 6 |
| 100,000 | 1,610 | 7,546 | 436 |
| 200,000 | 2,140 | 14,092 | 1,752 |

The first excess-$2$ example is $p=3847$, with $\kappa(p)=20$,
$k_F(p)=18$, and a primitive witness $(3847,2360)$. A directed
breadth-first search on the projective line independently checks every
prime $p\le10000$.

### 7.1. Completeness of the half-tree enumeration

The C++ program traverses only the $R$-subtree rooted at $(2,1)$ (depth
$2$), and records a visited pair $(a,b)$ only when $a>b$. To justify this
filter, fix a primitive pair with maximum $n\ge2$. Swapping its coordinates
if needed preserves depth and gives $(n,b)$ with $1\le b<n$. If $(n,b)$ is
already in the traversed subtree, the filter records it. Otherwise it is
in the $L$-subtree. Its parent is $(n-b,b)$, and swapping that parent gives
$(b,n-b)$ in the $R$-subtree, because coordinate swap exchanges the two
root subtrees. The $R$-child of this swapped parent is $(n,n-b)$. The two
nodes $(n,b)$ and $(n,n-b)$ are right children of swapped parents, so they
have the same depth; also $n>n-b$, so the second node survives the filter.
For $n=2,b=1$ the two nodes coincide and are the traversed root.
Thus the minimum depth over recorded pairs equals the minimum over all
primitive pairs with maximum coordinate $n$.

By (6.1), the sieve need only assign each recorded maximum coordinate to
its prime divisors and take the minimum depth. The half-tree completeness
argument and the depth-$28$ cutoff certify the reported minima for every
prime in the census.

The companion directory `experiments/farey_bad_prime_depth/` contains
the census, its replay programs, and the exact integer comparisons
used in Section 5.1.

## 8. Conclusion

The Fibonacci envelope identifies the earliest possible instability,
but very few primes lie close to it. Run counts bound sublogarithmic
windows, while weighted coordinate moments bound fixed relative windows
and the fraction of bad primes at a prescribed cutoff. The density-one
separation is an order estimate; it does not determine a limit for
$\kappa(p)/\log_\varphi p$.

## References

1. W. Chen, *Anchored Farey Classification and Catalan--Fibonacci Envelopes for Rational Defect Dynamics: Sharp Stabilization and Mean Deficit Growth*, RIME Paper XXII, version 2.0 (2026). DOI: [10.5281/zenodo.25751367](https://doi.org/10.5281/zenodo.25751367).
2. J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of* $\mathrm{SL}_2(\mathbb F_p)$, *Annals of Mathematics* 167 (2008), 625--642. DOI: [10.4007/annals.2008.167.625](https://doi.org/10.4007/annals.2008.167.625).
3. C. Aistleitner, B. Borda, and M. Hauke, *On the distribution of partial quotients of reduced fractions with fixed denominator*, *Transactions of the American Mathematical Society* 377 (2024), 1371--1408. DOI: [10.1090/tran/9065](https://doi.org/10.1090/tran/9065).
4. I. D. Shkredov, *On some results of Korobov and Larcher and Zaremba's conjecture* (2026). [arXiv:2603.14116v2](https://arxiv.org/abs/2603.14116v2).
5. X. Zhang, *Expansion in* $\mathrm{SL}_2(\mathbb Z/q\mathbb Z)$ *and Zaremba's conjecture* (2026). [arXiv:2605.02518v2](https://arxiv.org/abs/2605.02518v2).
6. R. Paulin, *Largest values of the Stern sequence, alternating binary expansions and continuants*, *Journal of Integer Sequences* 20 (2017), Article 17.2.8. [arXiv:1608.08322](https://arxiv.org/abs/1608.08322).
7. R. P. Stanley, *Some linear recurrences motivated by Stern's diatomic array*, *American Mathematical Monthly* 127 (2020), 99--111. DOI: [10.1080/00029890.2020.1677104](https://doi.org/10.1080/00029890.2020.1677104).
8. S. Bettin, S. Drappeau, and L. Spiegelhofer, *Statistical distribution of the Stern sequence*, *Commentarii Mathematici Helvetici* 94 (2019), 241--271. DOI: [10.4171/CMH/460](https://doi.org/10.4171/CMH/460).
