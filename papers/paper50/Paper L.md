# Composable Witness Geometry
## Factorial Left-Action Obstructions and Singular Relaxation of Metric Rigidity

**WuJun Chen**

Independent Researcher | December 20, 2026

**Paper L | Version 1.0**

*RIME Paper L, version 1.0. Exact left-action factors and metric relaxation
on the circular complete-log monoid.*

## Abstract

We study exact composition on the minimal complete-log monoid of a circular
fusion system. Rank-four left contexts read pairwise order in a family
of terminal histories: any deterministic left-action factor separating two
fixed terminal outputs has at least $\lfloor n/2\rfloor!$ attained terminal
states. This yields a factorial obstruction for independent one-hot factors,
distinct from the dimension bounds for unrestricted Euclidean codes.
For such codes, we retain the exact product on code points but allow its
joint Lipschitz constant to be $1+\epsilon$.
At fixed unit-ball gap $0<s<\sqrt2$, the minimum dimension $c_n(s;\epsilon)$
satisfies $\log c_n(s;\epsilon)=\Theta_s(\log n+\log(1/\epsilon))$, uniformly
for $e^{-n}\le\epsilon\le 1/2$. The lower bound combines common right
summaries with interaction energy and a robust Fourier rank estimate;
near-orthogonal codes give the matching logarithmic scale.
For varying positive slack, polynomial dimension is possible exactly
when $\log(1/\epsilon_n)=O(\log n)$, and subexponential dimension exactly
when $\log(1/\epsilon_n)=o(n)$.
For each fixed size the minimum dimension is locally constant at zero
slack. At subcritical gap any fixed positive slack makes the retained
fraction of the exact dimension tend to zero. Consequently, the size limit
and the zero-slack limit of the dimension-retention ratio do not commute.
At $s=\sqrt2$ that fraction is always at least $1/2$.

**Keywords:** finite monoids; left-action factors; Euclidean dimension;
Lipschitz relaxation; Gram rank; singular limits.

## 1. The Carrier and the Realization Contract

On the cyclic sites $\mathbb Z/n\mathbb Z$, let $p(i)=i+1$ and let $d$ send
site $1$ to $0$, fixing every other site. Begin with one labeled atom at each
site. When $d$ finds both ports occupied, the two packets fuse, and the
ordered parent record lists the packet at $0$ before the packet at $1$.
All other moves are silent. Words are executed in chronological order.

A generated summary consists of the final placement map $M$ and the
complete ordered effective log $L$. If the second summary is $(N,K)$, their
product is

$$
(M,L)(N,K)=(N\circ M,\ L\mathbin{\Vert}\Phi_M(K)),
$$

where $\Phi_M$ pulls back both parents of each event under $M$ and erases
the event if either parent has empty preimage. Paper XLVIII \cite{chenContext2026} identifies
the minimal complete-log quotient $X_n$: it drops the terminal site at
rank one, and retains the full placement at ranks at least two. We use the
resulting chronological monoid product without making further
identifications. Write $T_n$ for its terminal states and

$$
C_n=|X_n|=n!+\sum_{j=2}^n \frac{n!}{j!}\,j\binom nj .
$$

In particular, $\log C_n=\Theta(n\log n)$ and $|T_n|=n!$. We use two
additional facts from \cite{chenContext2026,chenFusionV2_2026}. First, a terminal log is specified by an
ordering of the source boundaries: the first $n-1$ are deleted in order and
the last survives. All such schedules are realizable. Second, placements
with the same named packets in the same cyclic order can be connected by
silent words. The latter is Proposition 3.3 of XLV v2.0, whose Section 2
allows any finite atom set: the nonempty packets are disjoint and cover
that set, independently of the sites. Neither placement needs to be
reachable from a singleton start.

An $s$-separated unit-ball code is a map $E:X_n\to B_2^d$ with
$\|E(x)-E(y)\|\ge s>0$ for distinct $x,y$. For $\epsilon\ge0$, the **joint
contract** requires

$$
\|E(xy)-E(x'y')\|^2
\le (1+\epsilon)^2
   \bigl(\|E(x)-E(x')\|^2+\|E(y)-E(y')\|^2\bigr). \tag{1}
$$

Write $c_n(s;\epsilon)$ for the least feasible $d$. The output remains
the exact product on code points; only the metric constant changes.
We distinguish this contract from uniform control of every complete
right translation (minimum $u_n$), or of each left and right translation
separately (minimum $b_n$), with constant $1+\epsilon$ in both cases.
All three minima use the same unit ball and gap. Fixing one input gives
$u_n\le b_n\le c_n$. At zero slack, nonexpansion of $p,d$ implies
nonexpansion of every right translation. At positive slack the same
reasoning gives a word-length-dependent bound, not the uniform contract
defining $u_n$.

Paper XLVIII identifies the necessary states, and Paper XLIX \cite{chenGeometry2026}
studies the dimension forced by exact nonexpansive right updates.
Here the same carrier is used to ask two different questions: what must
a factor preserve to support left contexts, and how does relaxing a metric
inequality change the dimension needed for exact composition?

Sections 2 and 3 establish the left-factor obstruction and finite metric
bounds. Section 4 determines the polynomial and subexponential thresholds
for the absolute dimension. Section 5 compares the relaxed and exact
dimensions through fixed-size stability and retention limits.

### 1.1. Related Work

**Context congruences and comparison queries.** The syntactic
congruence is the two-sided version of Myhill–Nerode equivalence; the
categorical treatment of Adámek, Milius, and Urbat \cite{adamek2018} places it in a
general theory of recognition. For the fixed monoid $X_n$, Theorem 2.1
counts the terminal images retained by deterministic left updates that
separate two fixed outputs. The counting step is the classical
deterministic one-way argument \cite{roughgarden2015}: different permutations have
different comparison answers, so two such inputs cannot be given the
same message. The model-specific step is implementing every comparison
by a rank-four left context with the same two possible terminal outputs.

**Metric algebra and semigroup actions.** Quantitative equational
reasoning studies algebraic operations together with bounds on
distances \cite{mardare2016}. The zero-slack joint inequality (1) uses the same
$\ell_2$ product rule as the $p=2$ case of the $p$-subadditivity in
Bubenik and Elchesen's theory of commutative metric monoids \cite{bubenik2022}.
Their universality results concern commutative monoids equipped with
a metric. Here the monoid is noncommutative and fixed, and the metric
is induced by a Euclidean realization whose dimension is optimized.
Schröder \cite{schroeder2006} obtains isometric linearizations of suitable
nonexpansive actions on Banach spaces; that problem begins with a
given metric and does not impose our finite-dimensional Euclidean
joint-product constraint.

**Dimension reduction and packing.** Johnson–Lindenstrauss embeddings
and random-sign variants \cite{johnson1984,achlioptas2003} give the scale of
the positive-slack upper bound. Section 3.1 constructs a near-orthogonal
code with a one-sided inner-product band, which controls both separation
and the joint Lipschitz constant. At the critical gap, Rankin's orthoplex
bound \cite{rankin1955} imposes a separate packing obstruction without
any dynamics.

**Perturbation and rank.** Alon's perturbed-identity rank bounds \cite{alon2009}
start from prescribed large diagonal and small off-diagonal entries.
Here common right summaries first force approximate comparison invariance
without prescribing a metric or a large diagonal.
Quantitative interaction energy then supplies a nonzero trace budget
after tensor Fourier compression. The midpoint rule produces enough
spectral coordinates above the perturbation threshold. The contribution
is the passage from the actual action to a robust rank lower bound
and a matching logarithmic slack scale.

## 2. Left Contexts Read the Order of Terminal Histories

**Theorem 2.1 (terminal left-factor obstruction).** For $n\ge4$ there
are two distinct terminal states $t_+,t_-\in T_n$ such that the following
holds. Let $h:X_n\to Q$ be a map to a finite set. Suppose every left
translation has a deterministic update $F_a$ with
$h(ax)=F_a(h(x))$, and $h(t_+)\ne h(t_-)$. Then

$$
|h(T_n)|\ge\lfloor n/2\rfloor!.
$$

It suffices to assume such updates for left multiplication by the two
raw letters.

**Proof.** Put $m=\lfloor n/2\rfloor$, write $e_i=(i,i+1)$ for the
source boundaries, and keep $e_{n-1}$ as survivor. In the resulting cut
path, first delete the $m$ boundaries $e_0,e_2,\ldots,e_{2m-2}$ in any
permutation $\pi$; then delete the remaining ordinary boundaries in
increasing index order. The terminal states $t_\pi$ are actual states
by the boundary-order realization theorem. During the first phase, the
variable boundaries are disjoint and each event joins two singletons.

Fix one rank-four log $H$ and name its current packets
$P_1,P_2,P_3,P_4$ in cyclic order. For two variable boundaries $e_a,e_b$
with $a<b$, use the silent routing theorem to place the four packets at
$a,a+1,b,b+1$, keeping $H$ unchanged. Let $x_{a,b}$ be that prefix.
Filtering the first phase of $t_\pi$ through this prefix retains exactly
the records $(P_1,P_2)$ and $(P_3,P_4)$, in their order in $\pi$.

To identify the last record, an edge event on the cut path survives
filtering precisely when its two components immediately before deletion
both contain marked sites. For two consecutive marks, this happens at
the last-deleted edge in their interval: a component can reach its mark
exactly when the intervening edges have already gone. The interval
between the two marked pairs is completed at $e_{b-1}$, the last
remaining edge there in the increasing second phase. The interval through
the survivor never contributes a record. The parents at $e_{b-1}$,
after pullback, are $(P_1\cup P_2,P_3\cup P_4)$ in that order. Equivalently,
there can be no fourth record, since the rank-four prefix ends at rank
one. Thus the complete output is one of two fixed terminal logs: append
the two pair records in the indicated order to $H$, then append their
common final record. These outputs do not depend on $a,b$.

Two different permutations reverse some pair of variable boundaries.
If their terminal images under $h$ coincided, the common left prefix for
that pair would give equal images of $t_+$ and $t_-$. Hence all $m!$
witnesses have distinct images in $h(T_n)$. For the generator assertion,
left multiplication by $a_1\cdots a_k$ is implemented by
$F_{a_1}\circ\cdots\circ F_{a_k}$; the last letter acts first. Choose a word
representative for each prefix. No internal product on $Q$ is needed. $\square$

**Corollary 2.2 (independent one-hot architecture).** Let $E$ be an injective code of the form

$$
E(x)=\bigoplus_j \sqrt{\alpha_j}\,e_{h_j(x)}
$$

with $\alpha_j\ge0$. If every positive-weight block supports
the deterministic left-letter equations of Theorem 2.1, then its real
dimension is at least $\lfloor n/2\rfloor!$. The identity one-hot block
gives the upper bound $C_n$, so the dimension in this architecture is
$\exp(\Theta(n\log n))$, even without a fixed gap.

**Proof.** At least one positive-weight block separates $t_+,t_-$. Its
orthogonal coordinates number at least the size of its attained terminal
image. The identity factor pays one coordinate per state. $\square$

This result counts states in a deterministic factor before translating
them into orthogonal coordinates. It does not imply a factorial lower
bound for a general Euclidean code with exact left action. If all left
translations have Lipschitz constant at most $1+\epsilon$, the same
contexts force the terminal witnesses to be separated by
$\|E(t_+)-E(t_-)\|/(1+\epsilon)$. Volume packing converts their number
to a logarithmic dimension bound, not a factorial one. Also, a
terminal state absorbs every word on its right, so these witnesses
isolate a genuinely left-context observation.

## 3. Finite Bounds for Joint Relaxation

**Theorem 3.1 (finite dimension bounds).** Let $n\ge3$,
$0<s\le\sqrt2$, and $\epsilon\ge0$. Put

$$
B_n=(n+1)(\lceil\log_2 n\rceil+1),\qquad
\beta=3s^2/8,\qquad
\delta_+(s,\epsilon)=\min\{1-s^2/2,\ 1-(1+\epsilon)^{-2}\}.
$$

The minimum $c_n(s;\epsilon)$ is attained and

$$
\left\lceil\frac{\log C_n}{\log(1+2/s)}\right\rceil
\le c_n(s;\epsilon)\le C_n. \tag{2}
$$

If $s<\sqrt2$ and $\epsilon>0$, then also

$$
c_n(s;\epsilon)\le
1+\left\lceil\frac{8(B_n+1)}{\delta_+(s,\epsilon)^2}\right\rceil. \tag{3}
$$

For every $2\le r\le\lfloor n/4\rfloor$ with
$\epsilon\le\beta/(32\cdot12^r)$, one has

$$
c_n(s;\epsilon)\ge 2^{1+\lceil\beta r/2\rceil}-1. \tag{4}
$$

At $\epsilon=0$, for the same range of $r$, the stronger estimate is

$$
c_n(s;0)\ge 2^{1+\lceil\beta r\rceil}-1. \tag{4a}
$$

### 3.1. Packing and the finite construction

Disjoint open balls of radius $s/2$ centered at the code points lie in
a ball of radius $1+s/2$, proving the packing bound in (2) by volume.
The one-hot code realizes the exact product with joint constant $1$:
different outputs require at least one different input, and all nonzero
squared distances are $2$. This proves feasibility for all the stated
slacks. A nonempty set of feasible natural dimensions has a minimum.

For (3), write $\delta=\delta_+(s,\epsilon)>0$. The bound
$C_n\le 2^{B_n}$ follows from $C_n\le n!(1+n2^n)$ and
$n\le2^{\lceil\log_2 n\rceil}$. More explicitly, with
$k=\lceil\log_2 n\rceil$, the two factors are at most
$2^{nk}$ and $2^{n+k+1}$, respectively. Label the states by distinct
$B_n$-bit strings. Write $x$ for a binary label in $\mathbb F_2^{B_n}$.
Set $m=\lceil8(B_n+1)/\delta^2\rceil$, take independent uniform rows
$w_1,\ldots,w_m$ in $\mathbb F_2^{B_n}$, and define

$$
u_x(j)=\frac{(-1)^{\langle w_j,x\rangle}}{\sqrt m},\qquad
\langle u_x,u_y\rangle
=\frac1m\sum_{j=1}^m(-1)^{\langle w_j,x+y\rangle}.
$$

For each nonzero difference $x+y$ the summands are independent fair
signs. Hoeffding's inequality gives failure probability at most
$2e^{-m\delta^2/8}$ for the bound
$|\langle u_x,u_y\rangle|\le\delta/2$. The same rows work for all
labels: the union bound runs over the $2^{B_n}-1$ nonzero differences,
with total failure probability at most
$2(2^{B_n}-1)e^{-(B_n+1)}<1$. Set
$v_x=(\sqrt{\delta/2},\sqrt{1-\delta/2}\,u_x)$ to obtain unit vectors
in dimension $m+1$ satisfying

$$
0\le\langle v_x,v_y\rangle\le\delta\qquad (x\ne y).
$$

The nonzero squared distances are now in $[2(1-\delta),2]$. The lower
endpoint is at least $s^2$, and the ratio of the two endpoints is at
most $(1+\epsilon)^2$. When outputs differ, the sum of the input
squared distances is at least the lower endpoint; when they agree, (1)
is trivial. This construction uses only the cardinality bound and
the fact that the product is a function.

### 3.2. Common right summaries and quantitative slice mass

Fix an actual rank-$r$ log. In disjoint consecutive four-site arcs,
place its named packets in cyclic order, one in each arc. Silent routing
realizes every such choice with the same history. The resulting grid
$[4]^r$ is injective in $X_n$, since no rank-$r$ placement is forgotten.

Compare two grid states coordinate by coordinate. If two pairs of grid
states have the same comparison vector, they admit a common silent
forward word and a common silent return word. Indeed, overlay two
copies of each placement using disjoint atom tags. The comparisons
determine the names and cyclic order of all nonempty overlay packets,
including the ties. These are placed partitions of the atom set
$\mathbb Z/n\mathbb Z\times\{0,1\}$ on the original $n$ sites, as
allowed by XLV v2.0, Section 2 and Proposition 3.3 \cite{chenFusionV2_2026}. Apply silent
routing to the overlays and project the word back to each copy; the
absence of a fusion in the overlay guarantees its absence in either
copy. The overlay is not itself assumed to be a state of $X_n$.

Each entire word acts by one right summary. For the squared distances
$a,b$ of two equally patterned pairs, (1) with a fixed right operand
gives $a\le (1+\epsilon)^2b$ and $b\le(1+\epsilon)^2a$.
Since $a,b\le4$, the same-pattern variation is bounded by

$$
|a-b|\le 4\bigl(1-(1+\epsilon)^{-2}\bigr)\le8\epsilon. \tag{5}
$$

The last inequality follows by multiplying by $(1+\epsilon)^2$ and
expanding, for $\epsilon\ge0$.

Let $F$ be the code array on the uniform product grid. If $M_i$ averages
coordinate $i$ and $Q_i=I-M_i$, let
$F_S=\prod_{i\in S}Q_i\prod_{i\notin S}M_i F$ and
$V_S=\mathbb E\|F_S\|^2$. These are orthogonal interactions. Their total
energy is at most one, and

$$
\sum_S |S|V_S=\sum_i\mathbb E\|Q_iF\|^2\ge \beta r .
$$

For the last inequality, take $X$ uniform on the grid and let
$X^{(i)}$ be obtained by independently resampling only coordinate $i$.
Conditional on the other coordinates, these give independent samples
of the same code array, so

$$
\mathbb E\|(Q_iF)(X)\|^2
=\tfrac12\,\mathbb E\|F(X)-F(X^{(i)})\|^2
\ge\tfrac12\cdot\tfrac34\,s^2=\beta.
$$

The probability $3/4$ is exactly the probability that the two samples
differ in coordinate $i$. Let
$t_0=\lceil\beta r/2\rceil$. Interactions of order below $t_0$ contribute
at most $t_0-1<\beta r/2$ to the weighted sum. Since every order is at
most $r$, the remaining interactions have total energy at least
$\beta/2$. There are at most $2^r$ of them. Hence some $S$ of size
$t\ge t_0$ has energy at least $\beta/2^{r+1}$.

Centering only the coordinates in $S$ retains that interaction,
and its energy is the mean of the fully centered energies of literal
slices with all outside coordinates fixed. Thus there is a
$t$-coordinate slice whose fully centered energy per point is
$v\ge\beta/2^{r+1}$. The comparison error (5) is unchanged on this slice.

### 3.3. From slice energy to rank in the presence of error

Let $M=4^t$, let $D$ be the squared-distance matrix on this slice, and
put $P=(I-\mathbf1\mathbf1^{\mathsf T}/4)^{\otimes t}$.
The fully centered Gram matrix $G=-PDP/2$ is positive semidefinite, has
rank at most $d$, and has trace $Mv$. Use the unnormalized Fourier columns
$U$ that in every coordinate omit the constant mode. Thus

$$
U^*U=MI,\qquad UU^*=MP,\qquad
A=U^*GU,\qquad \operatorname{tr} A=M^2v=:V .
$$

Let $D_0$ use one canonical pair per comparison pattern. In each
coordinate use $(0,1)$ for $<$, $(0,0)$ for $=$, and $(1,0)$ for $>$.
Reversing a pattern swaps the pair, so $D_0$ is symmetric. By (5) the
entries of $D-D_0$ have absolute value at most $8\epsilon$. Put
$A_0=-U^*PD_0PU/2$. For any Fourier-coordinate vector $z$,

$$
|z^*(A-A_0)z|
\le 4\epsilon\Big(\sum_x |(Uz)_x|\Big)^2
\le 4\epsilon M^2\|z\|^2 =:\Delta\|z\|^2 . \tag{6}
$$

The comparison-dependent matrix $D_0$ is a linear combination of
tensor products of the equality, strict-upper, and strict-lower
indicators. On the mean-zero coordinates their centered eigenvalues
are $1,(-1+\mathrm i z)/2,(-1-\mathrm i z)/2$ at $z\in\{-1,0,1\}$,
respectively. To see this, let $H$ be the strict-upper indicator. The
centered skew operator $H-H^{\mathsf T}$ acts on a nonconstant Fourier
column $(\omega^j)_{j=0}^3$ by $(1+\omega)/(1-\omega)$: before centering
the additional term is a constant vector. The symmetric part
$H+H^{\mathsf T}$ is minus the identity after removing constants.
Tensoring the factors proves that $A_0$ is diagonal, with real
entries $\lambda(z)$ on $\{-1,0,1\}^t$ that satisfy the coordinate
midpoint rule. Opposite points have equal entries, by conjugation
and the reality and symmetry of $D_0$.

By (6) and positivity of $A$, the shifted values
$f(z)=\lambda(z)+\Delta$ are nonnegative and sum to at least $V$.
At least one point has value $V/3^t$ or larger. The midpoint rule
allows replacing zero coordinates by signs without decreasing the
value, giving a corner with value at least $V/3^t$. Its opposite has
the same value. Starting from either corner and replacing any subset
of its signs by zero loses at most a factor of two per replacement,
by nonnegativity and the midpoint rule. These two families of $2^t$
points meet only at the all-zero point. Thus at least $2^{t+1}-1$
coordinates have $f(z)\ge V/6^t$.

On that coordinate subspace (6) makes the quadratic form of $A$
strictly positive if $2\Delta<V/6^t$. The assumed budget gives this
strict inequality, including at its endpoint: using $t\le r$,

$$
8\epsilon\le\frac{\beta}{4\cdot12^r}
\le \frac{\beta}{4\cdot2^r6^t}
\le\frac{v}{2\cdot6^t}<\frac{v}{6^t}.
$$

Therefore $d\ge\operatorname{rank} A\ge2^{t+1}-1\ge2^{t_0+1}-1$.
This proves (4). The lower bound uses only the complete-right-summary
contract, since every use of (1) in its proof fixes the right operand.

At zero slack, some nonzero interaction has order
$t\ge\lceil\beta r\rceil$. Otherwise,

$$
\sum_S |S|V_S
\le (\lceil\beta r\rceil-1)\sum_S V_S
\le\lceil\beta r\rceil-1<\beta r,
$$

contrary to the weighted energy bound. Passing to a literal slice as
in Section 3.2 gives such an order $t$ with centered energy $v>0$.
Now (5) gives $D=D_0$, so $A=A_0$ and $\Delta=0$. The same midpoint
argument supplies at least $2^{t+1}-1$ positive diagonal entries:
their lower bound $V/6^t$ is strictly positive because $V=M^2v>0$.
Thus $d\ge2^{t+1}-1$, proving (4a) without a quantitative lower bound
on the interaction energy.

## 4. The Relaxation Scale and Its Two Thresholds

**Theorem 4.1 (uniform logarithmic scale).** Fix $0<s<\sqrt2$ and
let $\ell=\log(1/\epsilon)$ for $0<\epsilon\le1/2$. There are positive
constants depending only on $s$ such that, uniformly for sufficiently
large $n$,

$$
k_s(\log n+\min\{n,\ell\})
\le \log c_n(s;\epsilon)
\le K_s\min\{n\log n,\log n+\ell\}.
\tag{7}
$$

The same estimates hold for $u_n$ and $b_n$. In particular all three
have logarithmic dimension $\Theta_s(\log n+\ell)$ on
$e^{-n}\le\epsilon\le1/2$.

**Proof.** Choose

$$
r=\min\left\{\lfloor n/4\rfloor,\
  \left\lfloor\frac{\ell-\log(32/\beta)}{\log 12}\right\rfloor\right\}.
$$

For $\ell$ larger than a fixed $s$-dependent constant, this is at
least two and is bounded below by a positive constant times
$\min\{n,\ell\}$. Its definition ensures the budget in (4). In the
remaining bounded-$\ell$ case, the static bound suffices. In all cases
packing gives $\log c_n=\Omega_s(\log n)$, and the maximum of the two
lower bounds controls their sum up to a constant. For the upper bound,
$1-(1+\epsilon)^{-2}\ge8\epsilon/9$ when $\epsilon\le1/2$, and
$1-s^2/2$ is fixed and positive. Hence (3) is
$O_s(n\log n/\epsilon^2)$; the other upper bound in (7) comes from $C_n$.
The lower bounds apply to $u_n$, and the upper bounds apply to $c_n$,
so the ordering of the minima proves the remaining statements. $\square$

For any fixed positive slack, (2)–(3) give the sharper dimension
statement $\Theta_{s,\epsilon}(n\log n)$ for all three contracts.
Subcritical separation is essential: at $s=\sqrt2$, the static orthoplex
bound \cite{rankin1955} already forces dimension at least $\lceil C_n/2\rceil$,
regardless of the slack.

**Corollary 4.2 (polynomial and subexponential thresholds).** For any
sequence $0<\epsilon_n\le1/2$, each of the three dimensions in Theorem 4.1
is polynomially bounded if and only if
$\log(1/\epsilon_n)=O(\log n)$. Each is $\exp(o(n))$ if and only if
$\log(1/\epsilon_n)=o(n)$.

**Proof.** The upper bound in (7) gives sufficiency in both cases. If
$\log c=O(\log n)$ for any of the dimensions, the minimum term in the
lower bound cannot equal $n$ along an unbounded subsequence. If
$\log c=o(n)$, the same minimum divided by $n$ tends to zero, which
forces $\log(1/\epsilon_n)/n\to0$. $\square$

The estimates in (7) need not match when $\log(1/\epsilon)$ grows
faster than $n$. The first dimension drop at fixed size is considered
next.

## 5. Fixed-Size Stability and Singular Relaxation

**Theorem 5.1 (compactness plateau).** For a fixed finite carrier and
deterministic binary operation, assume positive gap and feasibility at
zero slack in a finite dimension. There is $\eta>0$ such that the
minimum joint dimension is constant for $0\le\epsilon<\eta$.

**Proof.** For each dimension $d$, the code arrays lie in a product of
closed unit balls. The gap inequalities and the relaxed product
inequalities define a closed subset of this compact product times
$[0,1]$; positive gap implies injectivity. Its projection to the
slack coordinate is compact. If $d_0$ is the exact minimum, the
finite union of these projections over $d<d_0$ is closed and omits
zero, so it misses a nonnegative neighborhood of zero. The
dimension-$d_0$ exact code remains feasible there. $\square$

**Theorem 5.2 (noncommuting retention limits).** For fixed
$0<s<\sqrt2$, put $R_n(s,\epsilon)=c_n(s;\epsilon)/c_n(s;0)$. Then

$$
\lim_{n\to\infty}\lim_{\epsilon\downarrow0}R_n(s,\epsilon)=1,
\qquad
\lim_{\epsilon\downarrow0}\lim_{n\to\infty}R_n(s,\epsilon)=0.
$$

**Proof.** At fixed $n$ the plateau gives the inner limit $1$. For
the reverse order, apply (4a) with $r=\lfloor n/4\rfloor$.
Since $r\ge n/4-1$ and $2^{1+\lceil\beta r\rceil}-1\ge2^{\beta r}$,
this gives $c_n(s;0)\ge k'_s e^{a_s n}$ for all sufficiently large $n$,
with $a_s=3s^2\log 2/32$ and $k'_s>0$. For each fixed positive
$\epsilon$, (3) is $O_{s,\epsilon}(n\log n)$, so the inner size limit
is zero. $\square$

More quantitatively, for $0<\epsilon\le1/2$ the same argument gives

$$
R_n(s,\epsilon)\le
\min\left\{1,\
\frac{A_s n\log n}{\epsilon^2 e^{a_s n}}\right\}
$$

for a constant $A_s$ and all sufficiently large $n$. In particular,
if $\epsilon_n=e^{-\kappa n}$ and $0<\kappa<a_s/2$, then
$R_n(s,\epsilon_n)\to0$, while Theorem 4.1 still gives
$c_n(s;\epsilon_n)=\exp(\Theta_{s,\kappa}(n))$. A vanishing retained
fraction and an exponential absolute dimension are compatible.

**Corollary 5.3 (upper bound on the first dimension drop).** Fix
$0<s<\sqrt2$ and define

$$
\epsilon_{\mathrm{drop}}(n,s)
=\inf\{\epsilon>0:c_n(s;\epsilon)<c_n(s;0)\},
$$

with $+\infty$ for the empty set. For all sufficiently large $n$,
the drop set is nonempty and

$$
0<\epsilon_{\mathrm{drop}}(n,s)
\le O_s\!\left(\sqrt{\frac{n\log n}{c_n(s;0)}}\right)
\le O_s\!\left(\sqrt{n\log n}\,e^{-a_s n/2}\right),
\qquad a_s=\frac{3s^2\log 2}{32}.
$$

**Proof.** Theorem 5.1 gives the positive lower bound. If
$A_s n\log n/\epsilon^2$ is the construction upper bound for
$0<\epsilon\le1/2$, take
$\epsilon=\sqrt{2A_s n\log n/c_n(s;0)}$. The exact exponential lower
bound ensures that this is at most $1/2$ for large $n$. The resulting
upper bound is at most $c_n(s;0)/2$, so a strict drop occurs. Using
the exact exponential lower bound again gives the last estimate.
Thus no positive plateau radius works uniformly in $n$ at a fixed
subcritical gap. $\square$

**Corollary 5.4 (critical retention).** For $n\ge3$ and every
$\epsilon\ge0$,

$$
\tfrac12\le R_n(\sqrt2,\epsilon)\le1 .
$$

Moreover,

$$
c_n(\sqrt2;\epsilon)=\left\lceil\frac{C_n}{2}\right\rceil
\qquad (\epsilon\ge\sqrt2-1). \tag{8}
$$

**Proof.** Two points of the unit ball at distance at least $\sqrt2$
have nonpositive inner product, and zero cannot belong to a code of
size at least two at this gap. Normalizing the code points to the
sphere preserves nonpositivity, so the orthoplex bound \cite{rankin1955} gives
$c_n(\sqrt2;\epsilon)\ge\lceil C_n/2\rceil$. Monotonicity under slack
and the exact one-hot code give
$c_n(\sqrt2;\epsilon)\le c_n(\sqrt2;0)\le C_n$. Divide by the exact
dimension. The lower bound holds even for slack varying with $n$.

For the reverse bound in (8), put $d=\lceil C_n/2\rceil$ and assign
distinct vertices of the orthoplex $\{\pm e_1,\ldots,\pm e_d\}$ to
the states. This is a unit-ball code whose nonzero squared distances
lie in $[2,4]$. If two products differ, their output squared distance
is at most $4$, while at least one input pair differs and hence the
sum of input squared distances is at least $2$. If the products
agree, the inequality is immediate. Thus (1) holds with joint
Lipschitz constant $\sqrt2$, and therefore whenever
$\epsilon\ge\sqrt2-1$. The packing lower bound proves equality.
The same argument gives the critical-gap optimum $\lceil N/2\rceil$
for any deterministic binary operation on a finite set of size
$N\ge2$ at this slack; associativity is not required. $\square$

## 6. Sources of Rigidity

There are three distinct sources of rigidity on the same carrier:

| Rigidity | Source | Effect of metric slack |
|---|---|---|
| Deterministic left factors | Rank-four contexts read terminal order. | Exact factor equations retain the factorial image bound. |
| Dynamical Euclidean rank | Common right summaries and the comparison spectrum. | At subcritical gap, Section 4 gives the absolute dimension thresholds. |
| Critical packing | At gap $\sqrt2$, distinct code points have nonpositive inner products. | The static bound persists and is attained when $\epsilon\ge\sqrt2-1$. |

At a fixed subcritical gap, three questions remain: the exact joint
dimension's growth between exponential and factorial scales; matching
first-drop bounds beyond the positivity and exponential upper estimate
of Corollary 5.3; and matching asymptotics for superexponentially small
slack in (7).

The contract is imposed on the finite code set. Kirszbraun extension
and projection can extend its Lipschitz product to the whole ball as
a map, but do not in general preserve associativity or a unit off the
code points.

## 7. Computational Artifacts

Sources and reproduction instructions are in `experiments/paper50/`
of the
[RIME Lite repository](https://github.com/dooven-prime/rime-lite).
The statement map covers the finite bounds, slack thresholds, stability,
retention and critical-gap optimum. Independent raw-word checks at $n=4,5,6$ supplement the
all-parameter left-context argument.

## 8. Conclusion

Exact composition carries both an algebraic cost and a metric cost.
Left contexts retain factorially many terminal images in deterministic
factors. At a fixed subcritical gap, the matched slack window controls
the logarithm of Euclidean dimension. Fixed-size stability is compatible with a
vanishing retained fraction as size grows; at the critical gap, static
packing prevents that collapse.
