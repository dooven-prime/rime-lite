# Uniform Finite-Field Route Profiles

### Pole-Preimage Classification, Sharp Stability, and Generic Counting in Marked Modular Carriers

**WuJun Chen**

Independent Researcher

*RIME Paper XXI, version 2.0. Labelled route survival on the marked
projective line, with sharp reduction criteria and an exact generic counting series.*

***

## Abstract

For the modular action on a projective line marked by infinity and its
complement, an itinerary can be supported at every step without any point
realizing the whole route. The prefix preimages of infinity determine all
survivors. For the alphabet $(S,R,R^{-1})$, there are 14 zero routes among
45 depth-two candidates over fields with $q\ge3$ elements, and
$$
115+\mathbf 1_{\operatorname{char}F=2}
  +19\mathbf 1_{q=2}+\mathbf 1_{q=3}
$$
among 216 depth-three candidates. At fixed depth, the full labelled profile
agrees with characteristic zero exactly when the characteristic divides no
nonzero prefix-pole determinant and the projective line is larger than the
maximal pole-class count. Over a nontrivial extension of the prime field,
only the characteristic test is needed; all such extensions of a given
characteristic have the same profile.
Each fixed finite field has a rational counting series. Over $\mathbb Q$,
the generic series is algebraic but not rational, and the number of
nonzero routes satisfies $N_d^{\rm gen}\sim(5/54)d\,3^d$.

**Keywords:** modular group; finite fields; projective line; marked itineraries; routed products; algebraic generating functions.

## Notation {.unnumbered}

| Symbol | Meaning |
|---|---|
| $F$, $q$, $p$ | finite field, its cardinality, and its characteristic |
| $X_F=\mathbf P^1(F)$ | projective line $F\cup\{\infty\}$ |
| $C_0$, $C_1$ | marked sectors $\{\infty\}$ and $F$ |
| $\mathcal A=\{S,R,U\}$ | labelled alphabet |
| $G_k$, $z_k(w)$ | $k$th prefix and its pole $G_k^{-1}(\infty)$ |
| $\operatorname{Surv}_F(w,s)$ | initial survivors of the complete route |
| $\mathcal B_d$, $\mathcal N_d(F)$, $\mathcal Z_d(F)$ | supported, nonzero, and zero-route sets |
| $B_d$, $N_d(F)$, $Z_d(F)$ | corresponding counts |
| $\mathcal Z_d^{\rm gen}$, $c(w)$, $c_{\max}(d)$ | generic zero-route set, pole-class count, and maximal class count |
| $D_d$, $E_d$ | prefix-determinant spectrum and exceptional characteristics |

## 1. Introduction

An itinerary specifies a word and the sector visited at each step. Its
individual transitions may all be possible even when no starting point
realizes them in sequence. We study this distinction for the marking
$$
X_F=\mathbf P^1(F)=F\cup\{\infty\},
\qquad C_0=\{\infty\},\quad C_1=F,
$$
with the three labelled fractional-linear maps
$$
S(x)=-1/x,\qquad R(x)=-1/(x+1),\qquad
U(x)=R^{-1}(x)=-1-1/x.
$$
Every letter forbids precisely the transition $0\to0$, so the supported
language is the same over all finite fields. To decide realizability, the
$k$th prefix $G_k=a_k\cdots a_1$ supplies the unique starting point
$z_k=G_k^{-1}(\infty)$ that visits infinity at step $k$. Theorem 3.1 uses
these poles to classify the full labelled profile, not just its cardinality.
Theorem 4.1 separates pole collisions under reduction from exhaustion of the
finite carrier; Section 5 exhibits both effects explicitly at low depth.

Fixing the field gives a finite survivor automaton and a rational counting
series (Section 6). Evaluating over $\mathbb Q$ instead leads to a walk on
a tree of triangles. Section 7 extracts the generic counting series and
the constant $5/54$ from returns to infinity.

### 1.1. Related work

Coset diagrams encode the modular generators as edges and triangles
\cite{higmanMushtaq1983}. Mushtaq studies circuit words over finite and
real-quadratic fields \cite{mushtaq1998}; conditions for a connected
fragment are expressed through words fixing a common vertex
\cite{mushtaq1988,mushtaqRazaq2014}. Here the action and the marked point
are fixed. A prefix-pole collision is a fixed-point condition for the
intervening subword, but a full itinerary also prescribes which visits
to the mark are forbidden.

Section 6 uses standard subset determinization and rational-series methods
\cite{rabinScott1959,berstelReutenauer2011}. The determinant test in Section 4
is related to the study of integral arrangements under reduction
\cite{athanasiadis1996,kamiyaTakemuraTerao2008}. Here the determinants
control coincidences of points in a projective line, and a separate size
condition controls whether their complement is empty.

Paper VII v3.0 \cite{paper7} obtains the exact two-step zero-route ratio
$2/9$ for a fixed Rubik sectorization, and Paper XX v2.0 \cite{paper20}
factors routed products by carriers. The present projective model instead
determines which starting points survive each whole labelled route.

### 1.2. Correction to the zero-route definition

The [v1.0 deposit](https://doi.org/10.5281/zenodo.22078884) displayed only
endpoint projectors. Definition 2.1 inserts every intermediate projector;
Example 2.3 distinguishes the two zero tests. The depth-two labels $011$
and $110$ are corrected in the proof; each still contributes five zeros.

## 2. Marked itineraries and routed products

Throughout, $F$ is a finite field of cardinality $q\ge2$. Fractional-linear maps are extended to $\mathbf P^1(F)$ in the usual way \cite{lidlNiederreiter1997}. We use the integral lifts
$$
\widetilde S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad
\widetilde R=\begin{pmatrix}0&-1\\1&1\end{pmatrix},
\qquad
\widetilde U=\begin{pmatrix}-1&-1\\1&0\end{pmatrix}.
$$
All three lie in $\operatorname{SL}_2(\mathbb Z)$ and induce the maps in
the introduction after reduction to the prime subfield. The projective
map $U$ is the inverse of $R$. We retain the labels in
$\mathcal A=\{S,R,U\}$ and use their permutation action on $X_F$.

A word $w=(a_1,\ldots,a_d)$ acts chronologically in the displayed order: the point after $k$ steps is $G_k(x)=a_k\cdots a_1(x)$. Put $G_0=\mathrm{id}$. On $V_F=\mathbb C^{X_F}$, define $P_a e_x=e_{a(x)}$ and let $Q_s$ be the coordinate projector onto $C_s$.

**Definition 2.1 (Supported and zero routes).**
A labelled route is a word $w=(a_1,\ldots,a_d)$ together with a sector path $s=(s_0,\ldots,s_d)\in\{0,1\}^{d+1}$. It is supported if
$$
a_k(C_{s_{k-1}})\cap C_{s_k}\ne\varnothing
\qquad(1\le k\le d).
$$
Its routed product is
$$
T_{w,s}
=Q_{s_d}P_{a_d}Q_{s_{d-1}}\cdots Q_{s_1}P_{a_1}Q_{s_0}.
$$
For the empty word the product is $Q_{s_0}$. A zero route is a supported
route with $T_{w,s}=0$. The initial survivor set is
$$
\operatorname{Surv}_F(w,s)
=\{x\in X_F:G_k(x)\in C_{s_k}\text{ for }0\le k\le d\}.
$$
Applying the product to a basis vector shows that it sends $e_x$ to $e_{G_d(x)}$ if $x$ survives, and to zero otherwise. Hence $T_{w,s}=0$ exactly when the survivor set is empty.

Write $\mathcal B_d$ for the supported routes at depth $d$, partitioned
into $\mathcal N_d(F)$ and $\mathcal Z_d(F)$, the nonzero and zero routes.
Their cardinalities are $B_d$, $N_d(F)$ and $Z_d(F)$, respectively.

**Lemma 2.2 (Support and candidate count).**
Each letter has the support matrix
$$
\begin{array}{c|cc}
 & C_0&C_1\\ \hline
C_0&0&1\\
C_1&1&1
\end{array}
$$
with target rows and source columns. Thus $\mathcal B_d$ consists of the words and sector strings with no consecutive zeros, and
$$
B_d=3^dF_{d+3}\qquad(d\ge0),
$$
where $F_0=0,F_1=1,F_{m+2}=F_{m+1}+F_m$.

**Proof.** The values and poles are
$$
\begin{array}{c|ccc}
a&S&R&U\\ \hline
a(\infty)&0&0&-1\\
a^{-1}(\infty)&0&-1&0
\end{array}.
$$
No letter fixes infinity. Each has one finite pole and maps the remaining $q-1\ge1$ finite points to finite points. This proves the matrix. The number of binary strings of length $d+1$ without consecutive zeros is $F_{d+3}$, and there are $3^d$ labelled words. At depth zero the two sector choices are both nonzero. $\square$

**Example 2.3 (Endpoint projection does not impose an itinerary).**
Over $\mathbb F_5$, take $w=(S,R,S)$ and $s=0101$. The only possible source point follows
$$
\infty\longmapsto0\longmapsto-1\longmapsto1.
$$
The path requires infinity at the second step, so its routed product is zero. Its endpoint-projected word $Q_1P_SP_RP_SQ_0$ is nonzero. Every edge of the sector path is supported.

## 3. Prefix poles and the complete profile

For a fixed word, set
$$
z_k(w)=G_k^{-1}(\infty),\qquad
I_\nu(s)=\{k:s_k=\nu\}\quad(\nu=0,1).
$$

**Theorem 3.1 (Prefix-pole criterion).**
For every word and sector path,
$$
\operatorname{Surv}_F(w,s)
=\bigcap_{k\in I_0(s)}\{z_k(w)\}
\ \cap\
\bigcap_{k\in I_1(s)}\bigl(X_F\setminus\{z_k(w)\}\bigr).
$$
If $I_0(s)$ is nonempty, this set is a singleton precisely when all forced poles agree and none of the forbidden poles equals that point; otherwise it is empty. If $I_0(s)$ is empty, it is the complement of the entire prefix-pole set.

**Proof.** Since $G_k$ is bijective, $G_k(x)=\infty$ if and only if $x=z_k(w)$. Membership in $C_1$ is the complementary condition. Intersecting over all prefix positions proves the formula and both alternatives. $\square$

![Prefix poles determine survival. Fixing the field gives a finite automaton; fixing the depth gives an exact test for equality with the generic profile.](../../figures/paper21/fig1_prefix_pole_semantics.png)

### 3.1. Integral pole vectors

Write
$$
\widetilde G_k
=\widetilde a_k\cdots\widetilde a_1
=\begin{pmatrix}\alpha_k&\beta_k\\c_k&d_k\end{pmatrix},
\qquad v_k=(d_k,-c_k).
$$
The pole is the projective point represented by $v_k$. Unimodularity
makes $v_k$ primitive, so it remains nonzero after reduction. Over any
field, with the determinant evaluated in that field,
$$
z_i=z_j\iff\det(v_i,v_j)=0.
$$
For $i<j$ the same collision can be written
$$
z_i=z_j
\iff G_jG_i^{-1}(\infty)=\infty,
$$
with
$$
(\widetilde G_j\widetilde G_i^{-1})_{21}
=c_jd_i-d_jc_i=-\det(v_i,v_j).
$$
Thus a pole collision means the intervening subword $a_j\cdots a_{i+1}$
fixes the mark.

### 3.2. The characteristic-zero profile

Evaluate the integral maps over $\mathbb Q$. Let $\mathcal Z_d^{\rm gen}$ be the supported routes with empty rational survivor set. Its indices are the same pairs $(w,s)$ as those of $\mathcal Z_d(F)$; comparing the sets does not identify points of different fields.

For a word $w$, let $c(w)$ be the number of distinct rational poles $z_0,\ldots,z_d$.

**Proposition 3.2 (Pole classes determine the generic profile).**
The rational pole-equality relation determines the complete generic profile, and
$$
|\mathcal Z_d^{\rm gen}|
=3^dF_{d+3}
 -\sum_{w\in\mathcal A^d}\bigl(c(w)+1\bigr).
$$

**Proof.** Starting at a pole produces the itinerary whose zero positions are exactly that pole's equivalence class. Distinct classes give distinct itineraries. Consecutive poles cannot agree: if they did, the intervening letter would fix infinity. Each of these itineraries is therefore supported. Every rational point outside the finite pole set gives the all-finite itinerary. Theorem 3.1 shows that these $c(w)+1$ itineraries are all the nonzero ones for $w$. Subtracting from the candidate count proves the formula. $\square$

## 4. Sharp fixed-depth stability under reduction

For $d\ge1$, define the finite sets
$$
\begin{split}
D_d=\{\,|\det(v_i(w),v_j(w))|:\;&w\in\mathcal A^d,\quad
0\le i<j\le d,\\
&\det(v_i(w),v_j(w))\ne0\,\},\\
E_d=\{\,p\text{ prime}:&\ p\mid m\text{ for some }m\in D_d\,\}.
\end{split}
$$
Let
$$
c_{\max}(d)=\max_{w\in\mathcal A^d}c(w).
$$
Since there are $d+1$ prefix positions, $c_{\max}(d)\le d+1$.

**Theorem 4.1 (Sharp stability of the labelled zero-route set).**
Let $F$ be a finite field of characteristic $p$ and cardinality $q$. Then
$$
\mathcal Z_d(F)=\mathcal Z_d^{\rm gen}
\iff
p\notin E_d
\ \text{and}\
q+1>c_{\max}(d).
$$
In particular, if $q>d$, then $\mathcal Z_d(F)=\mathcal Z_d^{\rm gen}$ whenever $p\notin E_d$.

**Proof.** If $p\notin E_d$, reduction preserves the pole-equality relation:
the zero determinants stay zero and the nonzero determinants stay nonzero.
By Theorem 3.1, this gives the rational survival test for every itinerary
that visits infinity. For the all-finite itinerary it leaves exactly $c(w)$
excluded points. If $q+1>c_{\max}(d)$, their complement is nonempty for
each word, as over $\mathbb Q$.

Conversely, suppose first that $p\in E_d$. Then some word $w$ and indices $i,j$ satisfy $z_i^{\mathbb Q}\ne z_j^{\mathbb Q}$ but $z_i^F=z_j^F$. Define a sector path by
$$
s_k=
\begin{cases}
0,&z_k^{\mathbb Q}=z_i^{\mathbb Q},\\
1,&\text{otherwise}.
\end{cases}
$$
Consecutive rational poles are distinct, so this path has no consecutive zeros and is supported. Starting at $z_i^{\mathbb Q}$ realizes it over $\mathbb Q$. After reduction the same path forces one of the coincident poles $z_i^F,z_j^F$ to be visited and the other to be avoided, so Theorem 3.1 gives an empty survivor set over $F$. The corresponding route therefore lies in $\mathcal Z_d(F)$ and not in $\mathcal Z_d^{\rm gen}$. This comparison uses only the characteristic and remains valid on every finite extension of $\mathbb F_p$.

Finally suppose $p\notin E_d$ but $q+1\le c_{\max}(d)$. Choose a word with $c(w)=c_{\max}(d)$. Pole distinctions are preserved, so the reduced word still has $c(w)$ distinct poles. The all-finite itinerary then excludes every point of $X_F$ and is a zero route over $F$, while it remains nonzero over $\mathbb Q$.

The last sentence of the theorem follows from $c_{\max}(d)\le d+1$: the inequality $q>d$ forces $q+1>d+1\ge c_{\max}(d)$. $\square$

At depth three, $E_3=\{2\}$ and $c_{\max}(3)=4$. Thus $\mathbb F_3$ passes
the characteristic test but fails the size test, giving one extra zero
route (Section 5).

**Corollary 4.2 (Nested exclusion sets).**
For every $d\ge1$,
$$
D_d\subseteq D_{d+1},\qquad E_d\subseteq E_{d+1}.
$$

**Proof.** Extend a word by any letter. Its earlier prefixes and their determinants are unchanged. Taking prime divisors gives the second inclusion. $\square$

**Corollary 4.3 (Nontrivial extensions).**
If $r>1$, then
$$
\mathcal Z_d(\mathbb F_{p^r})=\mathcal Z_d^{\rm gen}
\iff p\notin E_d.
$$

**Proof.** All reduced poles lie in $\mathbf P^1(\mathbb F_p)$. If
$p\notin E_d$, their number for each word equals $c(w)$, so
$c_{\max}(d)\le p+1<p^r+1$. Theorem 4.1 then applies. If $p\in E_d$,
the collision witness in that theorem separates the profiles over every
extension. $\square$

**Corollary 4.4 (Common profiles of nontrivial extensions).**
Let $p$ be prime. If $F$ and $K$ are finite fields of characteristic $p$ with $|F|>p$ and $|K|>p$, then for every depth $d$
$$
\mathcal Z_d(F)=\mathcal Z_d(K).
$$
This common profile equals $\mathcal Z_d^{\rm gen}$ if and only if $p\notin E_d$.

**Proof.** Divisibility by $p$ determines every pole equality by the
determinant criterion, hence determines survival for all itineraries that
visit infinity. The all-finite itinerary survives on any nontrivial
extension because it has a point outside $\mathbf P^1(\mathbb F_p)$.
The profiles are therefore equal, and Corollary 4.3 gives the criterion
for agreement with the generic profile. $\square$

## 5. Exact low-depth classifications

Use
$$
v_a=a(\infty),\qquad \pi_a=a^{-1}(\infty),\qquad
e_{ab}=b(v_a).
$$
The entire two-step endpoint table is
$$
\begin{array}{c|ccc}
e_{ab}&b=S&b=R&b=U\\ \hline
a=S&\infty&-1&\infty\\
a=R&\infty&-1&\infty\\
a=U&1&\infty&0
\end{array}.
$$
This table remains valid in characteristic two, where $1=-1$.

### 5.1. Depth two

**Theorem 5.1 (Depth-two profile).**
If $q\ge3$, there are exactly 14 zero routes among 45 supported candidates. The zero counts by shape are
$$
\begin{array}{c|ccccc}
s&010&011&101&110&111\\ \hline
\text{zero count}&4&5&0&5&0.
\end{array}
$$

**Proof.** The five paths listed are precisely the supported length-two paths. For $010$, the source infinity returns to infinity exactly at the five infinite entries of the table. The other four pairs give zero routes. For $011$, these five infinite entries instead give the zero routes.

For $101$, the source $\pi_a$ always realizes the route. For $110$, the intermediate point must be $\pi_b$. Its unique preimage under $a$ is finite if and only if $\pi_b\ne v_a$. The equality $\pi_b=v_a$ holds for five of the nine pairs, giving five zeros.

For $111$, at most two finite starting points are excluded by the noninitial prefix poles. Since $q\ge3$, a survivor remains for each of the nine words. Summation gives 14. $\square$

Over $\mathbb F_2$, four additional all-finite routes vanish, giving 18 zeros. This follows from the two-state calculation in Section 5.3.

### 5.2. Depth-three shape criteria

**Theorem 5.2 (Shape-relative survival).**
For $w=(a,b,c)$ the eight supported sector paths have the following necessary and sufficient nonzero conditions:
$$
\begin{array}{c|l}
0101&v_a=\pi_b\\
0110&v_a\ne\pi_b\ \text{and }e_{ab}=\pi_c\\
0111&v_a\ne\pi_b\ \text{and }e_{ab}\ne\pi_c\\
1010&v_b=\pi_c\\
1011&v_b\ne\pi_c\\
1101&v_a\ne\pi_b\\
1110&v_b\ne\pi_c\ \text{and }e_{ab}\ne\pi_c\\
1111&\text{a finite starting point avoids all three noninitial prefix poles}.
\end{array}
$$

**Proof.** For paths beginning at infinity, trace the unique source through the table above. For $1010$ and $1011$, the first finite-to-infinity transition forces the source to $\pi_a$; the last two transitions are then decided by $v_b=\pi_c$ or its negation.

For $1101$, the first intermediate point must be $\pi_b$, with finite source precisely when $v_a\ne\pi_b$. The final letter sends infinity to a finite point.

For $1110$, the point after two steps must be $\pi_c$. Its preceding point is finite exactly when $\pi_c\ne v_b$. Its source point is finite exactly when $\pi_c\ne b(a(\infty))=e_{ab}$. These are the only additional restrictions.

Finally, the all-finite condition is $x\ne\pi_a$, $a(x)\ne\pi_b$, and $b(a(x))\ne\pi_c$. It excludes at most three finite initial points. $\square$

### 5.3. Characteristic and exhaustion

**Theorem 5.3 (Depth-three count).**
For every finite field $F$,
$$
B_3=216,\qquad
Z_3(F)=115+\mathbf 1_{\operatorname{char}F=2}
 +19\mathbf 1_{q=2}+\mathbf 1_{q=3}.
$$
The full shape decomposition is:

| Field regime | 0101 | 0110 | 0111 | 1010 | 1011 | 1101 | 1110 | 1111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb F_2$ | 12 | 22 | 20 | 12 | 15 | 15 | 20 | 19 |
| $\mathbb F_3$ | 12 | 23 | 19 | 12 | 15 | 15 | 19 | 1 |
| characteristic two, $q\ge4$ | 12 | 22 | 20 | 12 | 15 | 15 | 20 | 0 |
| odd characteristic, $q\ge5$ | 12 | 23 | 19 | 12 | 15 | 15 | 19 | 0 |

**Proof.** There are $3^3$ words and eight supported shapes. We count nonzero routes in the first seven shapes using Theorem 5.2.

For $0101$ there are five choices of $(a,b)$ with $v_a=\pi_b$, and three choices of $c$, giving 15 nonzero routes. The same count applies to $1010$. The complementary conditions for $1011$ and $1101$ each give $4\cdot3=12$ nonzero routes.

For $0110$, only four finite entries of $e_{ab}$ are eligible. The two entries equal to $-1$ each match the single pole $\pi_R$; the entry equal to zero matches the two poles $\pi_S,\pi_U$. The entry equal to $1$ matches no pole in odd characteristic, and matches $\pi_R$ in characteristic two. There are therefore four nonzero routes in odd characteristic and five in characteristic two. Among the $4\cdot3=12$ eligible triples, the others give the nonzero $0111$ routes.

For $1110$, the pairs $(b,c)$ with $v_b\ne\pi_c$ are
$$
(S,R),\quad(R,R),\quad(U,S),\quad(U,U).
$$
The numbers of allowed first letters $a$ are respectively $3,1,2,2$ in odd characteristic and $2,1,2,2$ in characteristic two. This gives eight or seven nonzero routes. Subtracting each nonzero count from 27 proves the first seven columns.

For $1111$ and $q\ge4$, at most three finite points are forbidden, so every word survives. It remains to handle the two smaller fields.

Over $\mathbb F_2$, the finite-to-finite labelled edges are
$$
0\xrightarrow{R}1,\qquad
1\xrightarrow{S}1,\qquad
1\xrightarrow{U}0.
$$
Their transition matrix, in the order $(0,1)$ with source rows, is
$$
M=\begin{pmatrix}0&1\\1&1\end{pmatrix},
\quad
M^2=\begin{pmatrix}1&1\\1&2\end{pmatrix},
\quad
M^3=\begin{pmatrix}1&2\\2&3\end{pmatrix}.
$$
Every first letter has exactly one finite-to-finite source, so distinct paths counted here have distinct words. The sums of the entries are five at length two and eight at length three. This gives $9-5=4$ all-finite zeros at depth two and $27-8=19$ at depth three.

Over $\mathbb F_3$, exhaustion at depth three requires the first two noninitial prefix poles to be distinct and finite. The four possible pairs are
$$
(S,R),\quad(R,R),\quad(U,S),\quad(U,U).
$$
For each, the unique finite survivor after two exclusions has current image, respectively,
$$
1,\qquad1,\qquad-1,\qquad1.
$$
Among the letters, only $R$ has pole $-1$, and none has pole $1$. Hence the unique all-finite zero is $(U,S,R)$. All other first pairs leave at least two finite initial survivors, which one additional permutation and pole exclusion cannot exhaust.

The first seven zero columns sum to 115 in odd characteristic and 116 in characteristic two. Adding the all-finite column proves the formula. $\square$

The total 116 occurs both over $\mathbb F_3$ and over characteristic-two fields of size at least four, but the shape histograms differ. A scalar count does not determine the complete labelled profile.

## 6. Fixed-field automata and rational series

Fix $F$ for this section. A survivor state is $(s,A)$ with $A\subseteq C_s$, representing the current-image survivor set after a prefix. The two initial states are $(0,C_0)$ and $(1,C_1)$. For a label $a$ and a supported target sector $t$, put
$$
\tau_{a,t}(s,A)=(t,a(A)\cap C_t).
$$
The support condition is imposed on $(s,t)$, not on whether $A$ is empty.

**Proposition 6.1 (Survivor-subset construction).**
The reachable state set is finite, with at most $2+2^q$ states. After a labelled route prefix, its second component is exactly the set of current images of initial survivors. The route is nonzero if and only if this component is nonempty.

**Proof.** The current-image assertion follows by induction: apply the
next permutation and intersect with the next sector. There are two subsets
of $C_0$ and $2^q$ subsets of $C_1$. The two empty states retain their sector
labels, since their supported continuations still contribute candidates.
$\square$

Let $M_F$ be the transition matrix on the reachable states, with source rows and target columns. An entry counts the labels $(a,t)$ giving that transition. Let $u_F$ be the row selecting the two initial states, $\mathbf1$ the all-ones column, and $n_F$ the column indicating nonempty survivor states.

**Corollary 6.2 (Rational counting).**
For every $d\ge0$,
$$
B_d=u_FM_F^d\mathbf1,\qquad
N_d(F)=u_FM_F^dn_F,\qquad Z_d(F)=B_d-N_d(F).
$$
Their generating functions are rational. In particular,
$$
\sum_{d\ge0}N_d(F)z^d=u_F(I-zM_F)^{-1}n_F,
\qquad
\sum_{d\ge0}B_dz^d=\frac{2+3z}{1-3z-9z^2}.
$$

**Proof.** Matrix multiplication counts labelled walks with their initial sector choices. Proposition 6.1 identifies the accepted walks. The formal matrix geometric series gives the rational expression, whose denominator can be taken to be $\det(I-zM_F)$. The second expression follows from Lemma 2.2 and the Fibonacci recurrence. $\square$

Both the state space and the rational series are relative to the fixed field.

## 7. Generic counting series and asymptotics

Throughout this section the action is evaluated on $\mathbf P^1(\mathbb Q)$. Write $N_d^{\rm gen}=|\mathcal N_d(\mathbb Q)|$ and $Z_d^{\rm gen}=|\mathcal Z_d^{\rm gen}|$. Proposition 3.2 gives $N_d^{\rm gen}=\sum_w\bigl(c(w)+1\bigr)$.

### 7.1. Return walks

Let $a_k$ be the number of labelled words of length $k$ whose walk starting at $\infty$ does not return to $\infty$ in the first $k$ steps, and set $a_0=1$. Let $r_k$ be the number of labelled words of length $k$ that send $\infty$ to $\infty$, and set $r_0=1$. Write
$$
A(z)=\sum_{k\ge0}a_kz^k,\qquad
R(z)=\sum_{k\ge0}r_kz^k,\qquad
N^{\rm gen}(z)=\sum_{d\ge0}N_d^{\rm gen}z^d.
$$

**Theorem 7.1 (Pole counts from non-returning walks).**
For every $d\ge0$,
$$
\sum_{w\in\mathcal A^d}c(w)
=\sum_{k=0}^d 3^{d-k}a_k,
\qquad
N_d^{\rm gen}
=3^d+\sum_{k=0}^d 3^{d-k}a_k.
$$
The generating functions satisfy $R(z)A(z)=1/(1-3z)$ and
$$
N^{\rm gen}(z)
=\frac1{1-3z}
+\frac1{(1-3z)^2 R(z)}.
$$

**Proof.** The pole $z_0=\infty$ is always new. For $k\ge1$, the pole
$z_k$ differs from all earlier poles exactly when no nonempty suffix of
$(a_1,\dots,a_k)$ fixes infinity: $z_k=z_i$ if and only if
$a_k\cdots a_{i+1}$ fixes it. In the reversed inverse word
$(a_k^{-1},\dots,a_1^{-1})$, the prefix of length $k-i$ acts as
$(a_k\cdots a_{i+1})^{-1}$. It fixes infinity exactly when the original
suffix does. Reversal with inversion is a bijection of length-$k$ labelled
words, so $a_k$ counts the prefixes at which a new pole occurs. Each has
$3^{d-k}$ extensions to length $d$. Summing over $k$ gives the first identity;
the all-finite itinerary adds one per word.

Splitting each walk from infinity at its last visit there gives a return
word followed by a non-returning word. This proves $R(z)A(z)=1/(1-3z)$.
The second finite identity gives
$N^{\rm gen}(z)=(1+A(z))/(1-3z)$, yielding the stated series. $\square$

### 7.2. The rational triangle tree

The generators organize $\mathbf P^1(\mathbb Q)$ into triangles. The core triangle is $\{\infty,0,-1\}$. For each positive rational $x$ write
$$
T(x)=\Bigl\{x,-\frac1{x+1},-\frac{x+1}x\Bigr\}
=\{x,R(x),U(x)\}.
$$
The letter $S$ sends $x$ to the parent point $-1/x$, and
$$
S\bigl(R(x)\bigr)=x+1,\qquad
S\bigl(U(x)\bigr)=\frac x{x+1}.
$$
These are the two children of $x$ in the Calkin--Wilf tree rooted at $1$
\cite{calkinWilf2000}. The images of the positive rationals under $R$ and
$U$ are respectively the rationals in $(-1,0)$ and $(-\infty,-1)$, each
bijectively. Thus the triangles $T(x)$ partition the complement of the
core triangle. Their $S$ edges form the tree, attached at the edge
$-1\leftrightarrow1$.

Let $H(z)$ be the generating function for labelled walks that start at the root of one such subtree, return to that root, and never use the parent edge. The empty walk contributes $1$.

**Theorem 7.2 (Subtree returns).**
The series $H$ is the unique formal solution of
$$
z^2 H^2-(1-z-z^2)H+(1-z)=0
$$
with $H(0)=1$. Equivalently,
$$
H(z)
=\frac{1-z-z^2-\sqrt{1-2z-5z^2+6z^3+z^4}}{2z^2},
$$
where the square root is the branch with value $1$ at the origin.

**Proof.** At a positive rational $x$ the parent edge is the only exit
from its subtree. Let $X(z)$ count walks from a side vertex of $T(x)$ to
their first visit to $x$. The two side vertices have the same first-hit
series by symmetry of the two descendant trees and the two inverse
triangle labels. The first step either hits $x$, moves to the other side
vertex, or enters the child subtree. In the last case the walk must return
to the child root, counted by $H$, and traverse the child's parent edge
back to the side vertex. Hence
$$
X=z+zX+z^2 H X.
$$
Thus $X=z/(1-z-z^2 H)$. A first return at $x$ begins with one of the two
side steps and then follows a first-hit walk counted by $X$. Concatenating
first returns gives
$$
H=\frac1{1-2z^2/(1-z-z^2 H)}.
$$
Clearing the denominator produces the quadratic. The constant term forces $H(0)=1$, and the displayed radical is the corresponding branch. $\square$

![The rational triangle tree. The core connects to the subtree at $1$ along the $S$ edge from $-1$. The series $H(z)$ counts returns to $1$ without that edge.](../../figures/paper21/fig2_rational_triangle_tree.png)

### 7.3. The core return series

On the core triangle the effective adjacency, with the two labelled edges between $\infty$ and $0$ retained, is encoded by
$$
M(z)
=\begin{pmatrix}
1&-2z&-z\\
-2z&1&-z\\
-z&-z&1-z^2 H(z)
\end{pmatrix}.
$$
The last diagonal entry records the excursion from $-1$ into the subtree rooted at $1$.

**Theorem 7.3 (Generic generating functions).**
The return series is
$$
R(z)
=\frac{1-z^2 H(z)-z^2}
{(1-4z^2)\bigl(1-z^2 H(z)\bigr)-2z^2(1+2z)}.
$$
Consequently
$$
Z^{\rm gen}(z)
=\sum_{d\ge0}Z_d^{\rm gen}z^d
=\frac{2+3z}{1-3z-9z^2}
-\frac1{1-3z}
-\frac1{(1-3z)^2 R(z)}.
$$

**Proof.** A returning walk from infinity can enter the subtree only from
$-1$. Every such excursion consists of the entry edge, a return counted
by $H$, and the exit edge, with total series $z^2H$. Replacing each
excursion by that weighted step gives the core resolvent $M(z)^{-1}$.
Its $(\infty,\infty)$ entry is $R(z)$; the cofactor and determinant yield
the displayed ratio. Subtract the series in Theorem 7.1 from the
candidate series of Corollary 6.2 to obtain $Z^{\rm gen}(z)$. $\square$

**Theorem 7.4 (Non-rationality).**
The series $H(z)$, $R(z)$, $N^{\rm gen}(z)$, and $Z^{\rm gen}(z)$ are
algebraic and not rational. In particular, neither characteristic-zero
count satisfies a finite constant-coefficient linear recurrence.

**Proof.** The discriminant $\Delta(z)=1-2z-5z^2+6z^3+z^4$ is not a
square in $\mathbb Q[z]$: a monic square root would be $z^2+az\pm1$,
and neither sign matches its coefficients. By unique factorization,
$\Delta$ is not a square in $\mathbb Q(z)$ either, so $H$ is not rational.
Theorem 7.3 gives $R$ as a fractional linear function of $H$ with
determinant $z^4(1+2z)^2\ne0$. Inverting this function excludes rationality
of $R$. Theorem 7.1 then excludes rationality of $N^{\rm gen}$, and
$Z^{\rm gen}=B-N^{\rm gen}$ is non-rational because $B$ is rational.
All four series are algebraic: $H$ is quadratic and the others are rational
functions of $H$ over $\mathbb Q(z)$. A finite constant-coefficient
recurrence would give a rational generating function. $\square$

### 7.4. Escape probability and asymptotics

**Theorem 7.5 (Generic asymptotic count).**
One has $H(1/3)=2$ and $R(1/3)=54/5$. With $\varphi=(1+\sqrt5)/2$,
$$
N_d^{\rm gen}\sim\frac5{54}\,d\,3^d,
\qquad
\frac{N_d^{\rm gen}}{B_d}
\sim
\frac{5\sqrt5}{54\varphi^3}\,d\,\varphi^{-d}.
$$

**Proof.** Set $\rho=67/200$. The signs of $\Delta$ at
$-7,-1,-1/2,\rho,1/2,1$ are $+,-,+,+,-,+$, respectively. Hence its
four roots lie in $(-7,-1)$, $(-1,-1/2)$, $(\rho,1/2)$ and $(1/2,1)$.
In particular $H$ is analytic on a neighbourhood of $|z|\le\rho$. A zero of the numerator
$1-z^2-z^2H(z)$ of $R$ would, by substitution into the quadratic for $H$,
give $z(1-z)(1+2z)=0$. At $z=0$ the numerator is $1$, so $1/R$ is also
analytic on a neighbourhood of $|z|\le\rho$.

The radical branch gives $H(1/3)=2$, and Theorem 7.3 gives $R(1/3)=54/5$.
Subtracting $(5/54)/(1-3z)$ from $A(z)=1/((1-3z)R(z))$ removes its only
pole on that disk. Cauchy's coefficient bound on $|z|=\rho$ gives
$a_k/3^k\to5/54$. Now
$$
\frac{N_d^{\rm gen}}{3^d}
=1+\sum_{k=0}^d\frac{a_k}{3^k}
$$
and Cesàro averaging give the first asymptotic. The second follows from $B_d=3^d F_{d+3}$ and $F_{d+3}\sim\varphi^{d+3}/\sqrt5$. $\square$

Thus $5/54$ is the probability that a uniform random labelled walk from
$\infty$ never returns there, and $Z_d^{\rm gen}/B_d\to1$.

**Corollary 7.6 (Two-term generic asymptotic).**
With $\rho=67/200$,
$$
N_d^{\rm gen}
=\left(\frac5{54}d+\frac{529}{108}\right)3^d+O(\rho^{-d}).
$$
After division by $3^d$, the error is $O((200/201)^d)$.

**Proof.** Set $g=1/R$ and $z_0=1/3$. Differentiating the quadratic in
Theorem 7.2 gives $H'(z_0)=45$. Substitution in Theorem 7.3 gives
$g(z_0)=5/54$ and $g'(z_0)=-137/12$. Taylor expansion in Theorem 7.1 yields
$$
N^{\rm gen}(z)
=\frac{g(z_0)}{(1-3z)^2}+\frac{1-g'(z_0)/3}{1-3z}+J(z).
$$
By the analyticity proved in Theorem 7.5, $J$ is analytic on a
neighbourhood of $|z|\le\rho$. The double pole contributes
$g(z_0)(d+1)3^d$, while Cauchy's bound gives $[z^d]J=O(\rho^{-d})$.
Combining with the simple pole gives the constant term $529/108$. $\square$

## 8. Relation to bounded-deficit dynamics

Restrict to the all-finite itinerary. If its current survivor set is $A\subseteq F$, the next survivor set is $A'=a(A)\cap F$. Define its complement $D=F\setminus A$. Because $a$ permutes $F\cup\{\infty\}$,
$$
F\setminus A'
=a(D\cup\{\infty\})\setminus\{\infty\}.
$$
This is exactly the defect update $\Phi_{a,F}$ used in Paper XXII v1.0 \cite{paper22}. The same identity holds over $\mathbb Q$, initially with $A=\mathbb Q$ and $D=\varnothing$.

The two problems share this branch of their dynamics. Here a fixed word depth bounds every examined prefix, and the classification includes all supported sector paths. The anchored Farey problem fixes a deficit bound and allows arbitrarily long execution.

## 9. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite)
provides Lean sources, a statement map and replay instructions under
`experiments/paper21/`. Finite-field checks compare direct itineraries with
prefix-pole survival and automaton counts. For Section 7, the algebraic
series agrees with rational walk enumeration through depth 16 and direct
pole enumeration through depth 10. The latter also gives the following
finite spectra:

| Depth $d$ | $D_d$ | $E_d$ |
|---:|---|---|
| 1--2 | $\{1\}$ | $\varnothing$ |
| 3--4 | $\{1,2\}$ | $\{2\}$ |
| 5--6 | $\{1,2,3\}$ | $\{2,3\}$ |
| 7--8 | $\{1,2,3,4,5\}$ | $\{2,3,5\}$ |
| 9--10 | $\{1,2,3,4,5,7,8\}$ | $\{2,3,5,7\}$ |

## 10. Conclusion

Prefix poles separate the effects of arithmetic collision and carrier
exhaustion on a fixed labelled action. At each fixed depth the entire
profile stabilizes under the stated reduction conditions, yet the
characteristic-zero count over all depths has no finite rational transfer
model. The probability of never returning to the marked point determines
the leading coefficient of its nonzero count.
