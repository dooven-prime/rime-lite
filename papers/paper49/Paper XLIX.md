# Dynamical Dimension Inflation in Circular Fusion Histories
**WuJun Chen**

Independent Researcher | December 10, 2026

**Paper XLIX | Version 1.0**

*RIME Paper XLIX, version 1.0. Euclidean separation and exact nonexpansive
realizations of the circular complete-log quotient.*

## Abstract

We study Euclidean realizations of the minimal complete-log quotient of
a circular coalescence action. At every fixed unit-ball gap
\(0<s<\sqrt2\), static separation needs \(\Theta_s(n\log n)\)
dimensions, whereas exact nonexpansion of the two marked updates
requires \(\exp(\Theta_s(n))\).
Common silent words force comparison-invariant distances on a grid of
actual placements. Conditional variance forces a high-order interaction
on a literal slice of that grid, and a tensor Fourier calculation forces
exponential Gram rank. A near-orthogonal log code with a norm budget
for irreversible rank loss gives the matching exponential order and
identifies the logarithmic rank scale as the gap approaches \(\sqrt2\),
where the minimum dimension has order \(C_n\), the quotient cardinality.
In polynomial dimension, we give an explicit full-space action at
gap \(\Theta(n^{-1})\), and a larger gap \(\Omega(n^{-1/2})\) with
an existence-level collapse extension. The hybrid construction also
attains the optimal order of normalized affine log-readout margin.
The optimal polynomial-dimensional state gap remains open.

**Keywords:** nonexpansive realization; Euclidean dimension; fusion history;
Gram rank; finite product variance; affine readout

## 1. Introduction and Realization Contract

Minimizing an observation and realizing its dynamics are different
problems. Paper XLVIII determines which circular fusion summaries
must be distinguished when only the complete ordered log is
observed. Here we hold that minimal quotient fixed. The question
is how many Euclidean coordinates it takes to separate the states
at a prescribed distance while running the two letters exactly,
without enlarging distances.

**Main result.** At any fixed gap \(0<s<\sqrt2\), a static
unit-ball code needs \(\Theta_s(n\log n)\) dimensions, while
an exact nonexpansive realization needs \(\exp(\Theta_s(n))\).
The state set and the gap are the same in both problems. The
lower bound comes from distances forced to agree by common silent
forward and return words. It applies
even when the updates are nonlinear and their evaluation cost is
unrestricted. The upper bound spends a decreasing squared-norm
budget on changes of the observed log.

On \(n\ge3\) cyclic sites start with the labelled singleton packets.
The chronological letters are \(p:i\mapsto i+1\) and \(d:1\mapsto0\),
with \(d\) fixing all other sites. A collapse with both ports occupied
emits the ordered pair of nonempty parents; the complete effective log
retains all such records. Let \(X_n\) be the actual minimal complete-log
quotient of Paper XLVIII v1.0 \cite{chenSummary2026}. Its states retain the log
and the literal placement at rank at least two, and only the log at
rank one. Write \(C_n=|X_n|\) and \(x\cdot a\) for a right-letter update.
We use XLVIII's quotient description and sharp right distinguishing
depth \(D_n=\lfloor 5n/3\rfloor-2\) (Theorems 3.2 and 4.4 there).
The rank-refined joint count in Paper XLV v1.0, Theorem 5.2 \cite{chenFusion2026},
gives \(n!\) terminal logs after dropping their phases. In particular,

$$
C_n=n!+\sum_{r=2}^n \frac{n!}{r!}\,r\binom nr,
\qquad \log C_n=\Theta(n\log n).
$$

The growth estimate follows from \(n!\le C_n\le n!n2^n\).
Write \(\mathfrak r_n(s)\) for the least dimension of a map \(E\) from
\(X_n\) into the closed Euclidean unit ball with minimum pairwise
distance at least \(s>0\), satisfying, for each \(a\in\{p,d\}\),

$$
\|E(x\cdot a)-E(y\cdot a)\|\le\|E(x)-E(y)\|.
\tag{1}
$$

Equivalently, this is minimum Gram rank: for a positive semidefinite
matrix \(G\) indexed by \(X_n\), the squared distances in (1) are
\(G_{xx}+G_{yy}-2G_{xy}\), and the unit-ball condition is \(G_{xx}\le1\).
By Kirszbraun's theorem \cite{kirszbraun1934} and projection to the ball, each
nonexpansive map on the code points extends to a 1-Lipschitz self-map
of the ball. These are individual extensions; efficient evaluation,
off-code action relations and joint nonexpansion of a product of
independent summaries require additional conditions. Section 4 provides
an explicit construction with full-ball action relations.

**Static comparison.** Place disjoint open balls of radius \(s/2\)
around the \(C_n\) points. They lie in a ball of radius \(1+s/2\),
so dimension \(d\) must satisfy \(C_n\le(1+2/s)^d\). For the
upper bound, sample \(C_n\) independent uniform vectors in
\(\{-1,1\}^d/\sqrt d\). For each pair the inner product is the
average of \(d\) independent fair signs. Writing \(q=1-s^2/2>0\),
the probability that their distance is less than \(s\) is at most
\(\exp(-dq^2/2)\). A union bound gives gap \(s\) in dimension
\(O(q^{-2}\log C_n)\). Thus the static order is
\(\Theta_s(\log C_n)=\Theta_s(n\log n)\).

Table 1 collects the five scales. The static and dynamical dimension
comparisons use the same quotient and fixed subcritical gap; the critical
endpoint and affine margin have separate normalizations.

**Table 1. Dimension and margin scales for the circular complete-log quotient.**

| Quantity | Scale | Contract |
| --- | --- | --- |
| Algebraic information | \(\log C_n=\Theta(n\log n)\) | Minimum attained-value cardinality from XLVIII |
| Static Euclidean dimension | \(\Theta_s(n\log n)\) | Fixed \(0<s<\sqrt2\), unit ball |
| Nonexpansive dynamical dimension | \(\exp(\Theta_s(n))\) | The same fixed gap and exact marked right updates |
| Critical dynamical dimension | \(\Theta(C_n)\) | Gap \(s=\sqrt2\) |
| Optimal affine log margin | \(g/K=\Theta(n^{-1/2})\) | Any dimension; matching hybrid construction in Section 4 |

**Related work.** Simultaneous transitions on state pairs are standard
in synchronization, for example in Eppstein \cite{eppstein1990}. We use mutual
reachability of pairs to force distance equalities, rather than finding
a word taking a pair to a singleton. Stable neural representations of
automata, such as Omlin and Giles \cite{omlinGiles1996}, use stable state
regions and recognize the original language. Our contract is exact
update of chosen code points and nonexpansion of their pairwise
distances at a prescribed gap.

Small distortion of pairwise distances, as in
Johnson and Lindenstrauss \cite{johnsonLindenstrauss1984}, need not preserve the exact inequalities
(1), which can be forced equalities. Bilu and Linial \cite{biluLinial2005}
study Euclidean dimension under an externally prescribed order of
distances. Roy \cite{roy2010} studies least dimension for the two distance
classes of a graph. Here the metric is chosen subject to inequalities
and equalities induced by the marked action, not by a preassigned
order or graph distance.

Schröder \cite{schroeder2008} linearizes bounded-orbit nonexpansive actions
in Banach spaces by starting from a given metric. For finite group
actions, Wang \cite{wang2022} gives dimension bounds for equivariant
manifold embeddings with orthogonal ambient actions. A
two-transitive permutation action already forces an equidistant
code under nonexpansion. The result here is the matching dimension scale
for a specified irreversible complete-log
action, forced by reversible routing on pairs rather than by a
two-transitive group of state permutations.

## 2. A Dynamical Lower Bound

**Theorem 1 (action-forced additive dimension bound).** For \(n\ge8\) and \(0<s\le\sqrt2\), put
\(r=\lfloor n/4\rfloor\), \(t=\lceil 3rs^2/8\rceil\). Then

$$
\mathfrak r_n(s)\ge
\left\lceil\frac{\log(n!)}{\log(1+2/s)}\right\rceil+2^{t+1}-1 .
\tag{2}
$$

**Proof.**

**Comparison invariance.** Fix an actual rank-\(r\) log, and put its
\(r\) packets in disjoint consecutive arcs of length four in their
cyclic order. The routing input is XLV v1.0, Proposition 3.3 \cite{chenFusion2026}:
two placements on the same \(n\) sites, with the same named
nonempty disjoint packets in the same cyclic order, are connected
by a fusion-free word in \(p,d\). Applying it from the chosen log's
placement shows that every choice of one site per arc gives a
state of that log fibre. These states form an actual grid \([4]^r\).

For two grid states \(x,y\), use the atom set
\(\{0,\ldots,n-1\}\times\{0,1\}\). At each site, take the union
of the first placement's packet with copy tag \(0\) and the
second placement's packet with copy tag \(1\), omitting empty
unions. These overlay packets are nonempty and pairwise disjoint.
Within an arc their names and order are fixed by whether its two
positions agree or which comes first. Equal comparison vectors
therefore give the same named overlay blocks in the same cyclic
order. Proposition 3.3 allows arbitrary initial placements, so it
applies to this auxiliary tagged system.

Projecting an overlay packet onto either copy, and ignoring empty
projections, recovers that component's placement. During a
fusion-free overlay word no \(d\) sees two occupied overlay ports,
so neither projection has a fusion. A forward word from the
proposition thus takes the two component placements to their
respective targets without changing either log. Apply the same
proposition with the two overlays exchanged to obtain a common
return word. Inequality (1) in these two directions gives equality
of squared distances. Thus the grid distances depend only on the
comparison vector, not on which literal sites realize it.

**Variance detects a literal slice.** Let \(F\) be the grid's code
array, with the uniform product law on \([4]^r\). Let \(M_i\) average
coordinate \(i\) and \(Q_i=I-M_i\). Expanding \(\prod_i(M_i+Q_i)\)
gives orthogonal terms \(F_S=(\prod_{i\in S}Q_i)(\prod_{i\notin S}M_i)F\).
For \(V_S=\mathbb E\|F_S\|^2\) we have

$$
\sum_{S\ne\varnothing}V_S\le1,\qquad
\sum_S |S|V_S=\sum_i\mathbb E\|Q_iF\|^2\ge 3rs^2/8.
$$

Indeed the conditional variance in coordinate \(i\) is half the
mean squared distance of two independent samples in that coordinate;
they differ with probability \(3/4\). If every \(|S|\ge t\) term
vanished, the weighted sum would be at most \(t-1\). Choose a
nonzero term with \(|S|\ge t\) and \(T\subseteq S\) of size \(t\).
By orthogonality \(\prod_{i\in T}Q_i F\ne0\). On some literal slice
with all coordinates off \(T\) fixed, centering in every free
coordinate thus gives a nonzero array.

**Rank of a centered slice.** Use the classical
distance-to-Gram principle \cite{schoenberg1935}. Put
\(P_4=I-\mathbf1\mathbf1^{\mathsf T}/4\),
\(P=P_4^{\otimes t}\), and \(W=(\mathbf1^\perp)^{\otimes t}\).
If \(G\) and \(D\) are the slice Gram and squared-distance matrices,
the centered Gram \(B=PGP=-PDP/2\) is nonzero and positive
semidefinite. With \(U_{ij}=\mathbf1_{i<j}\) the comparison-invariant
matrix \(D\) is a linear combination of tensor products of \(I,U,U^{\mathsf T}\).
On \(\mathbf1^\perp\), the compressed factors are \(I,(-I+A)/2,(-I-A)/2\),
where \(A=P_4(U-U^{\mathsf T})P_4\).
For \(\omega^4=1\), \(\omega\ne1\), the vector
\((\omega^j)_{j=0}^3\) is an eigenvector of \(A\) with eigenvalue
\((1+\omega)/(1-\omega)\). Indeed, before centering, the \(j\)-th
entry is \(-\omega^j-2\sum_{a<j}\omega^a\), which equals
\((1+\omega)\omega^j/(1-\omega)-2/(1-\omega)\). Centering removes
the constant. The three eigenvalues are \(0,\mathrm i,-\mathrm i\).

Thus the eigenvalues of \(B|_W\) are the values of a multiaffine
polynomial on \(\{-1,0,1\}^t\). They are nonnegative; they agree at
opposite grid points by complex conjugation. Multiaffine interpolation
at \(z\in[-1,1]^t\) assigns each corner \(v\) the nonnegative
coefficient \(\prod_i(1+v_i z_i)/2\). Since \(B\ne0\), some corner
\(v\) has positive value. Its coefficient is positive at every
grid point \(z\) for which \(z_i\ne-v_i\) for all \(i\).
The opposite corner contributes on its opposite box. Each box
contains \(2^t\) points and they intersect only at the all-zero point.
The rank is at least \(2^{t+1}-1\).

**Add the terminal dimension.** Every terminal code is fixed by
all right words. Within our fixed log fibre, mutual silent
reachability makes distances to each terminal code constant.
Subtracting squared-distance equations for two terminals shows
that the fibre's direction space is perpendicular to the terminal
direction space. The latter supports \(n!\) points of gap \(s\)
in a ball of radius at most one in its affine hull. Volume packing
in that hull gives the first term of (2); the centered slice gives
the second in its orthogonal complement. This proves the theorem.
$\square$

## 3. A Rank Budget and the Critical Gap

**Theorem 2 (rank budget and critical crossover).** Let \(n\ge3\) and set
\(q=1-s^2/2\). For \(0<s<\sqrt2\),

$$
\mathfrak r_n(s)\le\min\{C_n-1,\ O(q^{-2}n^4\log n\,2^n)\}.
\tag{3}
$$

Uniformly for \(n\ge8\), \(s_0\le s\le\sqrt2\), and fixed \(0<s_0<\sqrt2\),

$$
\log\mathfrak r_n(s)=
\Theta_{s_0}\!\left(\min\{\log C_n,\ n+\log(1/q)\}\right),
\qquad \log(1/0)=+\infty.
\tag{4}
$$

At the critical endpoint,

$$
\left\lceil C_n/2\right\rceil\le\mathfrak r_n(\sqrt2)\le C_n-1.
$$

**Proof.**

**Placement signature.** For nonterminal \(x=(M,L)\) put
\(\pi(x)=(\operatorname{im}M,M(0))\), and at rank one use one
absorbing signature. This signature evolves by the point map of
each letter without reading the log. The log determines the current
partition, and its cyclic packet order together with \(\pi(x)\)
recovers the placement, starting at the packet containing atom \(0\).
There are \(P=1+\sum_{j=2}^n j\binom nj\) possible signatures.
Rank never increases, and the log changes only on a rank drop.

**Log vectors.** Encode a log by its length and the ordered pairs
of minimum source atoms of its parents, padding to \(n-1\) pairs.
Replaying these pairs from singletons recovers the full ordered
parents, so \(B_0=O(n\log n)\) bits suffice. For \(0<\delta<1\),
a random binary matrix with \(O(\delta^{-2}(B_0+1))\) rows gives
normalized sign vectors \(u_L\) whose distinct inner products
have absolute value at most \(\delta/2\): test each nonzero input
difference, which has independent fair output bits, then union bound.
Append a common coordinate by setting
\(v_L=(\sqrt{\delta/2},\sqrt{1-\delta/2}\,u_L)\).
These vectors have norm one and distinct inner products in \([0,\delta]\).

**Charging rank loss.** Let \(h=q/n\), \(\delta=h/2\),
and \(a_j=s^2/2+jh\). Use
\(E(x)=\sqrt{a_{r(x)}}\,e_{\pi(x)}\otimes v_{L(x)}\).
The squared norms are at most one. Distinct states have inner
product in \([0,\delta]\), hence squared distance at least \(s^2+h\).
With no rank drop, both log vectors and norms are unchanged; the
signature update can only increase the old inner product. With
a rank drop, the sum of squared norms loses at least \(h\), paying
for a possible loss of old inner product of at most \(2\delta\)
in the squared distance. The two one-letter maps are therefore
nonexpansive on code points. The dimension is
\(O(Pn^2(B_0+1)/q^2)\); a regular simplex on all \(C_n\) points gives
the other upper bound.

**Near-critical lower bound.** The estimate is geometric: its endpoint
is the orthoplex bound \cite{rankin1955}, and Balla \cite{balla2024}
gives finer near-orthogonal spherical-code bounds. The following
elementary trace estimate suffices for (4).
For \(N=C_n\) unit-ball points, let
\(G\) be their Gram matrix. The off-diagonal entries are at most \(q\),
and the sum of all squared distances gives
\(\operatorname{tr}G\ge (N-1)(1-q)\). Since
\(\mathbf1^{\mathsf T}G\mathbf1\ge0\), the sum of the absolute values
of negative off-diagonal entries is at most \(N+qN(N-1)\).
Their squares are no larger than their absolute values. Thus
\(\operatorname{tr}(G^2)\le2N+(q+q^2)N(N-1)\).
The trace-rank inequality gives
\(\operatorname{rank}G\ge c_{s_0}N/(1+qN)\) for \(s\ge s_0\).
This is within a fixed factor of \(\min(N,1/q)\), with value of
order \(N\) when \(q=0\). Taking logarithms and combining with (2)
gives the lower half of (4). The simplex and (3) give the upper half.
At \(s=\sqrt2\), all pairwise inner products are nonpositive. Each
code vector is nonzero, so radial normalization gives \(N\) unit vectors
with the same nonpositive inner-product condition. If \(H\) is their
Gram matrix, then \(\operatorname{tr}H=N\), and
\(\mathbf1^{\mathsf T}H\mathbf1\ge0\) bounds the absolute sum of its
negative off-diagonal entries by \(N\). Since those entries have absolute
value at most one, \(\operatorname{tr}(H^2)\le2N\). The trace-rank
inequality gives dimension at least \(\lceil N/2\rceil\); the simplex
gives the upper bound \(N-1\). In particular,
\(\mathfrak r_n(\sqrt2)=\Theta(C_n)\).
$\square$

**Corollary 2.1 (fixed-gap dimension separation).** Fix
\(0<s<\sqrt2\). For the same \(X_n\) and the same unit-ball gap
\(s\), the minimum static Euclidean dimension is
\(\Theta_s(n\log n)\), and the minimum dimension with both exact
nonexpansive right-letter updates is
\(\mathfrak r_n(s)=\exp(\Theta_s(n))\).

**Proof.** The static bounds are those of Section 1. With \(s\)
fixed, the exponent \(t\) in (2) is linear in \(n\), while (3)
has logarithm at most \(n\log 2+O_s(\log n)\).
$\square$

## 4. Constructive Realization at Small Gaps

The lower bound (2) implies \(s=O(\sqrt{\log n/n})\) in any
polynomial-dimensional realization. The following two constructions
give different guarantees on the same Euclidean right action.

**Explicit local realization.** For \(n\ge5\), take one restriction
for each of the \(N=n(n-3)/2\) disjoint pairs of source-cycle edges.
Keep the four atoms of the pair, filter the log to them, and forget
their placement only at local rank one. Restriction commutes with
each update: intersection commutes with packet union and an empty
restricted parent emits no local event. Every source edge is covered,
as is the union of any two edges: disjoint pairs occur directly,
and the atoms of consecutive edges \(e_i,e_{i+1}\) are contained
in the block for \(e_i,e_{i+2}\). Each full fusion kills a source
boundary, since packets remain intervals in source order. The
restrictions give all comparisons of boundary death times,
including ties when the last two packets merge. These ordered
classes enumerate the full events. Starting from the singleton
partition, a boundary in each class identifies the parents in the
partition reconstructed so far. Its two-atom restricted record
identifies their port order. This recovers the full log from
the local logs alone. At nonterminal rank every packet touches
a live edge, whose restriction records its site. Hence the local
states determine the quotient state.

One-hot encode each local state and scale the orthogonal sum by
\(N^{-1/2}\). The gap is at least \(\sqrt{2/N}\) for both state and
local-log encodings. Both bounds are attained: fuse two disjoint
singleton edges in opposite orders. The placements agree and the
logs differ only in that ordering. A block detects the swap only
if it contains both edges, so exactly one block differs. Here
uniqueness follows because the graph induced by four sites in a
cycle of length at least five is a forest, which cannot have two
different perfect matchings. Each local state space has \(O(n^4)\) states
because it carries at most four labelled atoms. For a local map \(f\)
use the coordinate map \(z\mapsto(\max(\{0\}\cup\{z_i:f(i)=j\}))_j\).
Disjoint fibres make this map Euclidean nonexpansive on all real
inputs: the absolute change at an output coordinate is bounded by
the largest absolute input change on its fibre. Use permutations
for rotations. The nested maxima compose, and permutations merely
relabel fibres. The collapse is a nonidentity idempotent on the
finite \(X_n\), so no word containing it is bijective. Consequently
no equal global actions compare a pure permutation word with a word
that uses a max update. Within either class, equal global actions
give equal actions on each attained restriction, hence the same
continuous map. Thus all right-action relations hold on the
full ball, not just on the code. Both updates and log readout use
polynomial-size local tables and scans, in \(O(n^6)\) dimensions.

**Hybrid realization.** Use one block for each source edge, storing
a basis vector for its two ordered endpoint sites when they differ,
and zero otherwise. Scale their direct sum \(P(x)\) by \(1/\sqrt{2n}\).
This is nonexpansive on code points under either letter because each
block maps basis vectors to basis vectors or zero, and fixes zero.
If equal logs first split under a letter, some previously live edge
dies in one input. Its two site pairs were different, since otherwise
the same ordered parent packets would fuse in both inputs. The
squared distance in that block decreases from two to at most one
before scaling. The placement part thus loses at least \(1/(2n)\)
in squared distance.

Take the log vectors of Section 3 with \(\delta=1/(4n)\), and set
\(H(x)=\sqrt{b_{r(x)}}\,v_{L(x)}\) with \(b_j=(n+j)/(8n^2)\).
Use \(E(x)=P(x)\oplus H(x)\). Its squared norm is at most
\(1/2+b_n\le1\). At a first split, the increase in squared log
distance is at most \(2b_n=1/(2n)\), paid for by the placement
loss. If old logs differ, a rank drop loses at least \(1/(8n^2)\)
in the sum of squared log norms, covering a possible decrease in
twice their inner product of at most \(2b_n\delta\). With no rank
drop the log vectors are unchanged. This gives (1) in every case.
Equal-log distinct states differ in a live edge placement, yielding
squared gap at least \(1/n\). Different logs have squared gap at
least \((1-\delta)/(4n)\) in the log block alone. The dimension is
\(O(n^3\log n)\), and log readout is an orthogonal projection.
Kirszbraun extends the code-point collapse to the whole ball.

## 5. A Sharp Affine Readout Bound

**Theorem 3 (affine log-readout margin).** Let \(n\ge3\). For a unit-ball realization satisfying (1), suppose
\(R(z)=Az+b\) is a log readout, with \(\|A\|_{\mathrm{op}}\le K\)
and \(K>0\). Thus it is constant on each log fibre and separates
distinct log outputs by at least \(g>0\). In any state dimension,

$$
g/K\le 2/\sqrt{\lfloor n/3\rfloor}.
\tag{5}
$$

**Proof.** Set \(m=\lfloor n/3\rfloor\) and choose a log ending with
\(2m\) packets. In triple \(j,j+1,j+2\), where \(j=3(i-1)\) for
experiment \(i\), put its first packet at \(j\) and its second at
\(j+1\) or \(j+2\) according to an independent fair bit. Assign the
packets to the triples in their cyclic order. Fusion-free routing
attains all these placements with the chosen log. The experiment is
the fixed chronological word \(p^{[-j]_n}dp^{[j]_n}\): it maps
\(j+1\) to \(j\) and fixes every other site. Thus experiments do not
disturb later triples, and each produces its ordered fusion exactly
when the second packet is at \(j+1\). Within each parent branch the
child logs are constant and different.

Let \(V_i\) be the expected conditional variance of the code after
experiment \(i\), conditional on the first \(i\) bits. The common
nonexpansive word makes the variance before revealing the next bit
at most its previous value: conditional variance is half the mean
squared distance of two independent samples. Revealing the bit
subtracts \(\|\mu_0-\mu_1\|^2/4\), where the \(\mu_j\) are child
code means, by total variance. The affine readout commutes with
these means, so their distance is at least \(g/K\). Summing yields
\(m(g/K)^2/4\le V_0\le1\), as claimed.
$\square$

Section 4 attains the order \(n^{-1/2}\) for this normalized log margin. The upper bound
also holds if the convex hulls of the two child supports are
separated by \(g/K\) at every split. Mere pairwise separation of
different code points does not give this convex hull condition.

## 6. Dimension, Margin, and Constructivity

State gap \(s\) separates encoded summaries; log margin \(g/K\)
measures separation after a readout with Lipschitz constant \(K\).
The following comparisons keep these quantities distinct.

| Contract | State gap or log margin | Construction or obstruction |
| --- | --- | --- |
| Pure local restrictions | State gap \(\Theta(n^{-1})\) | \(O(n^6)\) dimensions; explicit updates and readout, with all right-action relations on the ball |
| Hybrid fusion budget | State gap \(\Omega(n^{-1/2})\) | \(O(n^3\log n)\) dimensions; projection readout, existence of a full-ball collapse |
| Affine log readout | Optimal \(g/K=\Theta(n^{-1/2})\) | Upper bound in any dimension; attained in order by the hybrid realization |

The readout gap gives a sufficient error budget for transporting an
exact separator to a perturbed execution. Suppose approximate updates
stay in the same ball and differ from their exact nonexpansive updates
by at most \(\eta\) on that ball. Starting with initial error at most
\(e_0\), after \(k\) letters the state error is at most \(e_0+k\eta\).
If the readout is \(K\)-Lipschitz and each output has additional error
at most \(\epsilon\), an exact output gap \(g\) at a separating suffix
survives whenever

$$
2K(e_0+D_n\eta)+2\epsilon<g.
$$

Under this budget, every inequivalent pair has a robust suffix of
length at most \(D_n\). The exact, zero-error executions show that
no smaller uniform suffix-length bound works.

The affine bound controls \(g/K\) in every dimension, whereas the
fixed-gap rank bound concerns \(s\) without a readout hypothesis.
A state code of gap \(s\) admits some
nonexpansive log readout with gap of order \(s\): rescale a static
constant-gap unit-ball log code by \(s/2\) and extend from the code
points. The extension need not be affine.

For polynomial-dimensional state separation with unrestricted readout,
the achievable and necessary gap bounds are respectively
\(\Omega(n^{-1/2})\) and \(O(\sqrt{\log n/n})\).

## 7. Computational Artifacts

The general geometry library, actual-model adapters, finite controls,
theorem-to-source correspondence and reproduction instructions accompany
this paper under `experiments/paper49/` in the
[RIME Lite repository](https://github.com/dooven-prime/rime-lite).
The formalization covers the code-point dimension bounds, the fixed-gap
static comparison and the affine readout upper bound. The continuous-ball
extensions and the matching hybrid margin construction are proved in the
text.

Finite enumeration checks reconstruction, one-letter updates, and the
off-code local maps for \(n=3,4,5\), including raw words through length
seven. These checks are independent of the all-parameter proofs.

## 8. Conclusion

At fixed subcritical gap, exact Euclidean nonexpansion requires
exponentially more coordinates than static separation of the same
complete-log quotient. Silent routing forces the comparison geometry
behind this lower bound, while irreversible rank loss supplies the
matching upper construction. Affine log readout has the separate,
dimension-independent optimal margin scale \(n^{-1/2}\), attained by a
polynomial-dimensional construction.
