# Anchored Farey Classification and Catalan-Fibonacci Envelopes for Rational Defect Dynamics

### Sharp Stabilization and Mean Deficit Growth

**WuJun Chen**

Independent Researcher

*RIME Paper XXII, version 2.0. Anchored Farey states and Catalan–Fibonacci envelopes, with an exact reduction criterion and mean deficit growth.*

***

## Abstract

Starting from the empty set of rational cusps, we adjoin infinity, apply a modular generator, and delete infinity. Restoring the marked point identifies the reachable sets of size $k\geq1$ with anchored Farey boundaries, counted by $\operatorname{Cat}_k+\operatorname{Cat}_{k-1}$. Positive Farey paths give four exact Fibonacci extrema: height $F_{k+1}$ and internal, global, and guarded determinants $F_k$, $F_{2k}$, and $F_{2k+1}$. Reduction preserves the labelled graph through deficit $k$ exactly when the characteristic avoids the prime divisors of the internal determinants through deficit $k+1$. These are detected by positive Farey coordinates, giving the sufficient bound $p>F_{k+1}$. For a uniform random word of length $d$, prefix-pole counting gives mean deficit $\frac5{54}d+\frac{313}{108}+O((200/201)^d)$.

**Keywords:** Farey tessellation; Catalan numbers; Fibonacci numbers; positive Farey paths; modular transformations; finite-field reduction

## Notation {.unnumbered}

| symbol | meaning |
|---|---|
| $\Phi_a$ | labelled defect transition for $a\in\{S,R,R^{-1}\}$ |
| $\mathcal C_k$, $\mathcal C_{\leq k}$ | exact and cumulative reachable rational states |
| $\widehat D$ | $D\cup\{\infty\}$ |
| $V_r$ | cusps occurring on positive Farey paths with $r$ edges |
| $H_k$ | exact-layer primitive-coordinate height |
| $M_k^{\mathrm{internal}}$ | largest determinant within one retained state |
| $M_k^{\mathrm{global}}$ | largest determinant in the cumulative cusp registry |
| $M_k^{\mathrm{guard}}$ | largest determinant after adding the one-step frontier |
| $\mathscr I_j$ | internal determinant spectrum through deficit $j$ |
| $\mathscr B_k$ | primes dividing some element of $\mathscr I_{k+1}$ |
| $F_k$, $\operatorname{Cat}_k$ | Fibonacci and Catalan numbers |

## 1. Introduction

Starting with the empty set of rational cusps, adjoin infinity, apply one of $S(x)=-1/x$, $R(x)=-1/(x+1)$, and $R^{-1}(x)=-(x+1)/x$, and delete infinity. We call the state's cardinality its deficit. Since a step can preserve deficit, bounding it does not bound word length. Theorem 1 proves that the resulting fixed-deficit search is nevertheless finite.

Restoring infinity turns a reachable state into the boundary of an anchored Farey patch. A step either re-roots the patch or attaches a triangle. Theorem 2 classifies all reachable boundaries; Corollary 3 counts their three anchored types. The same geometry gives exact Fibonacci bounds on heights and determinants (Theorem 4).

For reduction modulo a prime, the union of all cusps is finer data than the transition graph needs. Theorem 5 tests for collisions inside individual states, including states on the first step beyond the deficit cutoff. Section 7 exhibits reductions that preserve the graph even when distinct cusps in the union coincide. Section 8 uses the prefix-pole count of Paper XXI \cite{paper21} to compute the mean deficit at a fixed word length.

### 1.1. Related work

The Farey tessellation, its $PSL_2(\mathbb Z)$ action, and the coding of modular orbits by continued fractions are classical; Series identifies the rational cusps with the ideal vertices of the Farey tessellation \cite{series1985}. Binary trees of positive rationals, mediant insertion, and their matrix encodings are standard Stern-Brocot/Calkin-Wilf material \cite{graham1994,calkinWilf2000}. Continuants and their extremal arrangements are likewise established \cite{graham1994,ramharter1983}, and the Catalan convolution used in Section 4 is standard \cite{stanley2015}.

The route problem in \cite{paper21} fixes word depth while varying the field. The present cutoff instead bounds deficit and permits arbitrarily long re-rooting paths.

### 1.2. Corrections

The [version 1.0 deposit](https://doi.org/10.5281/zenodo.22109140) used a flag-budget argument for the Fibonacci envelopes and a guarded sufficient threshold for stabilization. The present text replaces the first by a direct coordinate and bilinear proof, corrects the base-edge transition label and the root-flag admissibility condition, and replaces the guarded threshold by the exact internal-determinant criterion.

## 2. Rational Defect Dynamics

### 2.1. Notation and exact candidate class

Write $\operatorname{Cat}_k=\frac{1}{k+1}\binom{2k}{k}$. The deficit-zero state is $\mathcal{C}_0=\{\varnothing\}$. The finite-field cumulative space is $\mathcal{C}_{\leq k}^{(F)}=\bigcup_{j=0}^k\mathcal{C}_j^{(F)}$. For all rational cusp calculations, fix the canonical primitive vectors

$$
v_\infty=(1,0),\qquad
v_{n/d}=(n,d),\qquad
d>0,\quad \gcd(|n|,d)=1.
$$

This convention is used for Farey adjacency, reduction, and every determinant below.

### Definition 2.1 (Farey boundary)

Let $B$ be a finite subset of $\mathbb P^1(\mathbb Q)$. If its projective-line cyclic order is

$$
(x_0,\ldots,x_m),
$$

call $B$ a **Farey boundary** when, for the canonical primitive vectors $v_i=v_{x_i}$,

$$
|\det(v_i,v_{i+1})|=1
\qquad(i\bmod m+1).
$$

For two vertices, the same Farey edge is traversed in both cyclic directions. A singleton is not a Farey boundary.

For a nonempty defect state $D$, put

$$
\widehat D=D\cup\{\infty\}.
$$

Call $D$ an **anchored Farey state** when $\widehat D$ is a Farey boundary and

$$
D\cap\{0,-1\}\ne\varnothing.
$$

A positive Farey path is an increasing sequence
$0=x_0<\cdots<x_r=\infty$ with consecutive vertices Farey adjacent.
The closing edge matters: for $n>1$, $\{0,1/n\}$ is not anchored
because the edge from $1/n$ to infinity has determinant $n$.

There are three disjoint marked types.

1. **zero-only:** the boundary consists of the base edge $\{0,\infty\}$ and a positive Farey path on its other side.
2. **negative-one-only:** the analogous boundary based at $\{\infty,-1\}$.
3. **both-anchors:** the boundary encloses the base ideal triangle $\{\infty,-1,0\}$ and may extend across each of its three sides.

### Lemma 2.2 (anchor-type decomposition)

Every anchored Farey state belongs to exactly one of the three marked types above. The anchor condition forces the corresponding base edge or base triangle.

**Proof.** Consider first the case
$$
D\cap\{0,-1\}=\{0\}.
$$

The boundary has two arcs from $\infty$ to $0$. Under $x\mapsto-x$, every nontrivial arc on the negative side becomes a nontrivial positive Farey path. Every such positive path contains $1$: if Farey neighbors $a/b<1<c/d$ skipped $1$, then $bc-ad=b(c-d)+d(b-a)\geq b+d\geq2$, contrary to determinant one. Hence every nontrivial negative-side arc contains $-1$. Since $-1$ is absent, that arc is the base edge $\{\infty,0\}$, and the complementary arc is the positive path in the definition of zero-only.

The integral symmetry $x\mapsto-1-x$ fixes $\infty$ and exchanges $0$ with $-1$. It gives the negative-one-only case and forces the base edge $\{\infty,-1\}$ whenever $0$ is absent.

If both anchors occur, their cyclic order is $(\infty,-1,0)$ up to reversal. The simple boundary splits into three anchor-to-anchor Farey arcs. Each arc lies on the exterior side of the corresponding edge of the base triangle; otherwise two boundary arcs would cross. Thus the base ideal triangle $\{\infty,-1,0\}$ lies inside the patch, and each exterior arc normalizes to a positive Farey path. The three cases are disjoint by their anchor intersections and exhaustive. $\square$

### 2.2. Deficit transition and finite-field model

Fix the alphabet $\mathcal A=\{S,R,R^{-1}\}$ and the integral representatives

$$
S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
R=\begin{pmatrix}0&-1\\1&1\end{pmatrix},\qquad
\widetilde{R^{-1}}
=-R_{\mathrm{alg}}^{-1}
=\begin{pmatrix}-1&-1\\1&0\end{pmatrix},
$$

where the algebraic matrix inverse is

$$
R_{\mathrm{alg}}^{-1}
=\begin{pmatrix}1&1\\-1&0\end{pmatrix}.
$$

For $a\in\mathcal A$, let $\widetilde a$ denote its integral representative, and write $a(x)$ for the induced projective action. The label $R^{-1}$ acts through $\widetilde{R^{-1}}$.

For $a\in\mathcal A$, define

$$
\Phi_a(D)=a(D\cup\{\infty\})\setminus\{\infty\}.
$$

If $\pi_a=a^{-1}(\infty)$ is the pole of $a$, then the modular action is injective on cusps and therefore

$$
|\Phi_a(D)|=|D|+1-\mathbf 1_{\{\pi_a\in D\}}.
$$

A transition either attaches one new cusp or re-roots at the same deficit.

For a finite field $F=F_q$ of characteristic $p$, write $\mathbb P^1(F)=F\cup\{\infty\}$ and let $\bar a$ be the reduction of the representative $\widetilde a$ over $F$. Define the finite-field transition intrinsically by

$$
\Phi_{a,F}(D)=\bar a(D\cup\{\infty\})\setminus\{\infty\},
\qquad
\mathcal{C}_k^{(F)}
 =\{D:\ |D|=k,\ D\text{ is reachable from }\varnothing\text{ by the }\Phi_{a,F}\}.
$$

For $F=F_p$, set $\Phi_{a,p}=\Phi_{a,F_p}$ and $\mathcal{C}_k^{(p)}=\mathcal{C}_k^{(F_p)}$. Because the matrices have entries in the prime field and the initial cusp is $\infty$, every reachable finite-field cusp lies in $\mathbb P^1(F_p)\subseteq\mathbb P^1(F_q)$.

### Lemma 2.3 (anchor and same-level transport)

Every nonempty successor contains $0$ or $-1$. If a transition preserves the deficit, then

$$
\widehat{\Phi_a(D)}=a\widehat D.
$$

**Proof.** The image of infinity is $0$ for $S,R$ and $-1$ for $R^{-1}$, so it is finite in every successor. If the deficit is preserved, the pole belongs to $D$; hence infinity is in $a(D)$ and the hatted identity follows after removing and restoring it. $\square$

### Lemma 2.4 (two-cusp rigidity)

An element of $PSL_2(\mathbb Z)$ fixing two distinct rational cusps pointwise is the identity. Consequently, for fixed distinct rational cusps $x,y$ and targets $x',y'$, at most one modular element sends $(x,y)$ to $(x',y')$.

**Proof.** Two fixed rational eigenlines force the two eigenvalues of a determinant-one integral matrix to be rational algebraic integers with product one. They are therefore both $1$ or both $-1$, giving $I$ or $-I$, the same element in $PSL_2(\mathbb Z)$. Compose two proposed transports for the uniqueness claim. $\square$

### Lemma 2.5 (finite anchored orbit slice)

For a finite cusp configuration $X$, let

$$
\mathcal N(X)=\{gX:\infty\in gX,
\quad gX\cap\{0,-1\}\ne\varnothing,\quad g\in PSL_2(\mathbb Z)\}.
$$

Then $\mathcal N(X)$ is finite and

$$
|\mathcal N(X)|\leq 2|X|(|X|-1).
$$

**Proof.** For a normalized image choose a preimage of infinity, a distinct preimage of one anchor, and the anchor itself. There are at most $2|X|(|X|-1)$ choices. Lemma 2.4 gives at most one group element per choice and hence at most one image. $\square$

**Theorem 1 (fixed-deficit finiteness).** For every $k$, the cumulative reachable set $\mathcal{C}_{\leq k}$ is finite and effectively enumerable.

**Proof.** Induct on $k$. From finitely many states below level $k$, there are finitely many first transitions that grow to level $k$. After the first such transition, every remaining transition preserves size. Lemma 2.3 identifies the hatted endpoint with a modular image of the finite seed, and the anchor is present, so all such endpoints lie in the finite orbit slice of Lemma 2.5. A finite union over the seeds proves finiteness, and exact breadth-first closure terminates. $\square$

## 3. Anchored Farey Classification

### Theorem 2 (anchored Farey classification)

For every $k\geq1$,

$$
D\in\mathcal{C}_k
\quad\Longleftrightarrow\quad
D\text{ is an anchored Farey state of cardinality }k.
$$

### Lemma 3.1 (boundary/patch correspondence)

Every nondegenerate Farey boundary uniquely bounds a finite connected union of Farey ideal triangles. Its dual is a finite connected subtree of the trivalent dual Farey tree. A two-vertex boundary is treated as the empty patch rooted at its Farey edge.

**Proof.** Suppose the boundary has $n\geq3$ ideal vertices. Its cyclically ordered Farey edges form a simple ideal $n$-gon. The fixed Farey tessellation determines the set of Farey triangles contained in this polygon. The polygon has hyperbolic area $(n-2)\pi$, while every Farey ideal triangle has area $\pi$; their interiors are disjoint. Hence the patch contains exactly $n-2$ triangles and is finite.

The dual is connected, with $n-2$ vertices and $n-3$ edges, so it is a tree. The tessellation uniquely determines the patch. Each of its ideal vertices belongs to the polygon's boundary vertex set, since those are the only points in its closure at infinity. The two-vertex convention gives the empty patch. $\square$

Under this correspondence:

- a zero-only state is a finite rooted patch attached on the non-base side of $\{0,\infty\}$;
- a negative-one-only state is attached on the non-base side of $\{\infty,-1\}$;
- a both-anchors state contains the base triangle and consists of three rooted side patches attached to it.

Orientation and root flag are retained with the patch.

### Lemma 3.2 (transition conjugacy)

Let $D$ be an anchored Farey state, and let $\pi_a=a^{-1}(\infty)$ for $a\in\mathcal A$. Adjoining infinity to the successor gives

$$
\widehat{\Phi_a(D)}=
\begin{cases}
a\widehat D,&\pi_a\in D,\\
a\widehat D\cup\{\infty\},&\pi_a\notin D.
\end{cases}
$$

In the first case the modular isometry preserves the oriented dual patch and changes the flag identified with the standard rooted flag. This is a same-deficit **re-root** move.

In the second case the state has exactly one anchor. Its base boundary edge is carried to an edge of the new standard Farey triangle:

| label | missing pole | carried boundary edge | attached triangle |
|---|---|---|---|
| $R$ | $-1$ | $\{\infty,0\}\to\{0,-1\}$ | $\{\infty,0,-1\}$ |
| $S$ | $0$ | $\{\infty,-1\}\to\{0,1\}$ | $\{\infty,0,1\}$ |
| $R^{-1}$ | $0$ | $\{\infty,-1\}\to\{-1,0\}$ | $\{\infty,-1,0\}$ |

The carried non-base path lies on the finite arc between the endpoints of the displayed edge. Adding infinity attaches the triangle on the other side, an **attach-leaf** move in the dual.

![Same-level re-rooting under $S$ and attach-leaf growth under $R$. Orange rings mark the root at infinity.](../../figures/paper22/fig1_reroot_attach_leaf.png)

### Lemma 3.3 (oriented root-flag connectivity)

Fix one finite oriented dual patch $P$. An oriented triangle flag consists of a Farey triangle and one of its cyclically marked ideal vertices. Declare the following flags admissible:

1. all three marked flags on every triangle of $P$;
2. for every boundary edge of $P$, the two flags on the exterior adjacent triangle whose marked vertex is an endpoint of that boundary edge.

Let $f_*$ be the standard positively oriented flag on $(\infty,0,-1)$ with marked vertex $\infty$. The stabilizer of a positively oriented Farey triangle is its cyclic order-three rotation group. Marking one ideal vertex removes this residual stabilizer, so $PSL_2(\mathbb Z)$ acts simply transitively on oriented triangle flags. For every flag $f$, let $g_f$ be the unique element satisfying

$$
g_f(f)=f_*.
$$

The induced labelled action is fixed by the convention

$$
\sigma_a(f):=g_f^{-1}a^{-1}f_*.
$$

By simple transitivity this is the unique flag with

$$
g_{\sigma_a(f)}=a g_f.
$$

For an admissible flag define the normalized defect state

$$
D_f=g_f(\partial P)\setminus\{\infty\},
$$

where $\partial P$ denotes the cusp set of the patch boundary. An internal flag makes both anchors boundary vertices; an exterior flag supplies exactly the anchor at the other endpoint of the shared edge. Conversely, Lemma 2.2 puts the normalized base triangle inside the patch when both anchors occur. When only one occurs, its edge to infinity is a boundary edge and the base triangle is exterior. Thus

$$
f\text{ is admissible}
\quad\Longleftrightarrow\quad
\infty\in g_f(\partial P)
\quad\text{and}\quad
\bigl(g_f(\partial P)\setminus\{\infty\}\bigr)\cap\{0,-1\}\ne\varnothing,
$$

and $D_f\cup\{\infty\}$ is the Farey boundary of the normalized patch. The graph of admissible flags under same-deficit $S$, $R$, and $R^{-1}$ moves is connected.

**Proof.** The labels $R$ and $R^{-1}$ rotate the marked corner of a triangle. The label $S$ crosses the edge that the current normalization sends to $\{\infty,0\}$. For $f'=\sigma_a(f)$, $a g_f(\partial P)$ contains infinity exactly when $\pi_a\in D_f$. It then also contains the anchor $a(\infty)$, so $f'$ is admissible and Lemma 3.2 gives

$$
\widehat{\Phi_a(D_f)}=a g_f(\partial P)
=g_{f'}(\partial P)=\widehat D_{f'}.
$$

All flags on one internal triangle are connected by the corner rotations. To cross an internal edge, rotate to the flag sending that edge to $\{\infty,0\}$, then apply $S$. The connected dual subtree therefore connects all internal flags. On an exterior triangle, the two admissible marks are the endpoints of the shared edge. One rotation connects those marks, and from the flag sending the shared edge to $\{\infty,0\}$, an $S$ step enters the incident internal triangle. For the two-vertex patch, $\Phi_{R^{-1}}(\{0\})=\{-1\}$ and $\Phi_R(\{-1\})=\{0\}$. $\square$

### Lemma 3.4 (admissible predecessor existence)

Let $P$ be a nonempty anchored patch. There exist an anchored patch $P^-$ with one fewer triangle, an admissible state $D^-$ representing $P^-$, a label $a\in\{S,R,R^{-1}\}$, and an admissible rooting $D'$ of $P$ such that

$$
\Phi_a(D^-)=D'.
$$

**Proof.** If $P$ is a single triangle, normalize it to the base triangle. Its predecessor can be the edge $\{\infty,0\}$: $\Phi_R(\{0\})=\{-1,0\}$.

Otherwise delete a leaf triangle $\tau$ from the dual tree. Its parent edge $e$ becomes a boundary edge of the smaller connected patch $P^-$. The two other sides of $\tau$ are boundary edges of $P$, so its third cusp is the unique vertex removed from $\partial P$.

View $\tau$ as the exterior triangle adjacent to $e$ in $P^-$. Choose one of the two exterior flags on $\tau$ whose marked cusp is an endpoint of $e$. This is an admissible flag of $P^-$, so its standard normalization gives an anchored one-anchor state $D^-$. Write $g$ for this normalization, so that $g(\tau)=\{\infty,0,-1\}$. If $g(e)=\{\infty,0\}$, choose $a=R$; if $g(e)=\{\infty,-1\}$, choose $a=R^{-1}$. In either case $a$ sends the missing third vertex of $g(\tau)$ to infinity. Lemma 3.2 therefore gives $\widehat{\Phi_a(D^-)}=ag(\partial P^-)\cup\{\infty\}=ag(\partial P)$. Thus the forward transition produces an admissible internal rooting $D'$ of the larger patch $P$, proving the displayed equality. $\square$

**Proof.** (Theorem 2.) The forward implication follows by induction from the two edge-rooted deficit-one states. Lemma 3.2 shows that a same-level move only re-roots the current patch and a growth move attaches one leaf, so every reachable positive-deficit state is anchored Farey.

For the reverse implication, take an anchored Farey state $D$. Lemma 3.1 gives its finite oriented dual patch $P$. If the patch is empty, $D$ is one of the two deficit-one base states. Otherwise Lemma 3.4 supplies a smaller anchored predecessor $D^-$, a label $a$, and a rooting $D'$ of $P$ with $\Phi_a(D^-)=D'$. By induction $D^-$ is reachable, hence the forward growth transition makes $D'$ reachable. Lemma 3.3 connects $D'$ to $D$ by same-level moves. These moves are reversible: $S$ is an involution, $R$ and $R^{-1}$ are mutual inverses, and the hatted same-level identity in Lemma 3.2 preserves the inverse pole condition. Therefore the required directed same-level path may be followed from $D'$ to $D$. $\square$

## 4. Catalan Enumeration

Let $P_k$ be the number of positive Farey paths from $0$ to infinity with $k$ edges. The base edge gives $P_1=1$.

As in the proof of Lemma 2.2, every nontrivial positive path passes through $1$. Splitting there, normalize the left and right segments by the determinant-one maps

$$
\begin{aligned}
[0,1]&\longrightarrow[0,\infty],\qquad x\longmapsto\frac{x}{1-x},\\
[1,\infty]&\longrightarrow[0,\infty],\qquad x\longmapsto x-1.
\end{aligned}
$$

Therefore

$$
P_k=\sum_{r=1}^{k-1}P_rP_{k-r},
\qquad P_1=1,
$$

and hence

$$
P_k=\operatorname{Cat}_{k-1}.
$$

The case $k=1$ consists of the two one-anchor base edges and has no both-anchor state. For $k\geq2$, the two one-anchor classes each contribute $\operatorname{Cat}_{k-1}$. A both-anchor hatted boundary has $k+1$ edges. Its three positive side-path edge counts are positive and sum to $k+1$, so its count is

$$
[x^{k-2}]\operatorname{Cat}(x)^3
=\operatorname{Cat}_k-\operatorname{Cat}_{k-1}.
$$

The equality follows from $x^2\operatorname{Cat}(x)^3=\operatorname{Cat}(x)-1-x\operatorname{Cat}(x)$, using the Catalan recurrence.

**Corollary 3 (Catalan enumeration).** Consequently Theorem 2 gives, for $k\geq1$,

$$
|\mathcal{C}_k|
=2\operatorname{Cat}_{k-1}
+\operatorname{Cat}_k-\operatorname{Cat}_{k-1}
=\operatorname{Cat}_k+\operatorname{Cat}_{k-1}.
$$

Together with $\mathcal{C}_0=\{\varnothing\}$, this gives

$$
\sum_{k\ge0}|\mathcal{C}_k|x^k
=(1+x)\operatorname{Cat}(x)
=\frac{(1+x)(1-\sqrt{1-4x})}{2x}.
$$

The coefficient sequence is OEIS A167422 \cite{oeisA167422}.

## 5. Fibonacci Envelope

### Determinant universes

For a cusp $x$, let $v_x$ be its primitive integral vector. Define

$$
U_{\leq k}=\bigcup_{D\in\mathcal{C}_{\leq k}}\widehat D.
$$

The cumulative internal and global extrema are

$$
\begin{aligned}
M_k^{\mathrm{internal}}
&=\max_{D\in\mathcal{C}_{\leq k}}
\max_{x,y\in\widehat D}|\det(v_x,v_y)|,\\
M_k^{\mathrm{global}}
&=\max_{x,y\in U_{\leq k}}|\det(v_x,v_y)|.
\end{aligned}
$$

For the one-step outgoing frontier, put

$$
G_k=\{\Phi_a(D):D\in\mathcal{C}_{\leq k},\
|\Phi_a(D)|=k+1,\ a\in\{S,R,R^{-1}\}\},
$$

$$
U_k^{\mathrm{guard}}
=U_{\leq k}\cup\bigcup_{E\in G_k}\widehat E,
\qquad
M_k^{\mathrm{guard}}
=\max_{x,y\in U_k^{\mathrm{guard}}}|\det(v_x,v_y)|.
$$

Finally let the exact-layer coordinate height be

$$
H_k=\max_{D\in\mathcal{C}_k}\max_{(n,d)=v_x,\ x\in D}
\max\{|n|,d\}.
$$

### Positive root words and typed determinant bounds

Let $V_r$ be the union of the vertex sets of all $r$-edge positive Farey paths. Identify each vertex with its nonnegative primitive vector. Put

$$
P=I,\qquad N=\widetilde{R^{-1}},\qquad M=R,
\qquad L=\begin{pmatrix}1&0\\1&1\end{pmatrix},
\qquad Q=\begin{pmatrix}1&1\\0&1\end{pmatrix},
$$

so that $L(x)=x/(x+1)$ and $Q(x)=x+1$. Here $N$ is the representative $\widetilde{R^{-1}}$ from Section 2.2.

### Lemma 5.1 (positive root coding)

Let $e_0=(0,1)$ and $e_\infty=(1,0)$. Then $V_1=\{0,\infty\}$, the registries are nested, and

$$
V_{r+1}=L(V_r)\cup Q(V_r).
$$

Consequently every $u\in V_r$ is $w e_\varepsilon$ for an $L/Q$ word $w$ of length $r-1$ and an endpoint $\varepsilon\in\{0,\infty\}$.

**Proof.** For the recursion, split any positive path at its forced vertex $1$. A vertex on the left or right subpath pulls back under $L$ or $Q$ to a vertex of a positive path with at most $r$ edges; nesting is obtained by inserting a mediant into any edge. This proves the first inclusion. Conversely, apply $L$ or $Q$ to an $r$-edge path and use the base edge on the complementary side of $1$; the resulting path has $r+1$ edges and contains the required image. The root-word statement follows by induction from the recursion. $\square$

### Lemma 5.2 (Fibonacci coordinate and bilinear bounds)

Let $F_0=0$ and $F_1=1$. For $r\geq1$, each nonnegative primitive vector $u=(a,b)$ representing a cusp in $V_r$ is componentwise dominated by at least one of

$$
e_r^+=(F_r,F_{r-1}),\qquad e_r^-=(F_{r-1},F_r).
$$

Both extremal vectors themselves occur in $V_r$. In particular, $a,b\leq F_r$ and $a+b\leq F_{r+1}$. For $r,s\geq1$ and $v=(c,d)\in V_s$, the following four nonnegative forms satisfy

$$
\begin{aligned}
ac+ad+bd&\leq F_{r+s}, & ac+bc+bd&\leq F_{r+s},\\
2ac+ad+bc+bd&\leq F_{r+s+1}, & ac+2bc+bd&\leq F_{r+s+1}.
\end{aligned}
$$

**Proof.** For $r=1$ the two endpoint vectors are exactly $e_1^+$ and $e_1^-$. Suppose the claim holds at $r$. Applying $L$ or $Q$ to a vector dominated by either corner produces one coordinate bounded by $F_r$ and the other by $F_r+F_{r-1}=F_{r+1}$. Lemma 5.1 then proves domination at $r+1$. The corners are attained inductively: $Qe_r^-=e_{r+1}^+$ and $Le_r^+=e_{r+1}^-$. The coordinate and sum bounds follow.

All four forms have nonnegative coefficients, so their maxima are bounded by evaluations at the four pairs of Fibonacci corners. Write $A=F_r$, $B=F_{r-1}$, $C=F_s$, and $D=F_{s-1}$; thus $A\geq B$ and $C\geq D$. For $ac+ad+bd$, the largest corner value is

$$
AC+AD+BC=F_{r+s},
$$

at $(u,v)=((A,B),(D,C))$. Its differences from the other three corner values are $B(C-D)$, $AC-BD$, and $D(A-B)$, all nonnegative. Exchanging $u$ and $v$ gives the bound for $ac+bc+bd$.

For $2ac+ad+bc+bd$, the largest corner is $((A,B),(C,D))$, with value

$$
2AC+AD+BC+BD=F_{r+s+1}.
$$

Its differences from the other three corner values are $A(C-D)$, $C(A-B)$, and $AC-BD$. Finally, $ac+2bc+bd$ is no larger than the preceding form evaluated at $((b,a),(c,d))$; the latter adds $ad\geq0$. The swapped vector obeys the same corner-domination rule. These bounds hold at every depth, including $r=1$ or $s=1$. $\square$

### Lemma 5.3 (typed positive-Farey determinant envelope)

For $r\geq1$, every primitive vector $(a,b)$ in $V_r$ satisfies

$$
\max\{a,b\}\leq F_r,\qquad a+b\leq F_{r+1}.
$$

If $\gamma$ is one positive Farey path with $r$ edges, then any two vertices $x,y$ of $\gamma$ satisfy

$$
|\det(v_x,v_y)|\leq F_r.
$$

For $r,s\geq2$, the determinant envelopes between the four typed arc registries are bounded as follows:

| typed pair | determinant bound |
|---|---:|
| same type among $N,M,P,L$ | $F_{r+s-2}$ |
| distinct types among $N,M,P$ | $F_{r+s}$ |
| $P,L$ | $F_{r+s-1}$ |
| $N,L$ or $M,L$ | $F_{r+s+1}$ |

The base cases involving $V_1$ are read directly from the two endpoints. The bounds $F_{r+s}$ for $N(V_r),P(V_s)$ and $F_{r+s+1}$ for $N(V_r),L(V_s)$ are attained by alternating Fibonacci rays.

**Proof.** The coordinate bounds are Lemma 5.2. For a single positive $r$-edge path with $r\geq2$, split it at the forced vertex $1$ into $L\gamma_a$ and $Q\gamma_b$, where $a,b\geq1$ and $a+b=r$. Two vertices on the same side satisfy the asserted bound by induction on $r$, since $L$ and $Q$ preserve determinants. For vertices on opposite sides, write $x=L(u)$ with $u=(a_0,b_0)\in V_a$ and $y=Q(v)$ with $v=(c_0,d_0)\in V_b$. Then

$$
|\det(x,y)|=a_0c_0+b_0c_0+b_0d_0\leq F_{a+b}=F_r
$$

by Lemma 5.2. The one-edge base path has determinant one.

For the typed bounds, Appendix A lists the signed form of every pair. Because each typed matrix has determinant one, the same-type problem is $|\det(u,v)|$. If $r=2$, then $V_2$ consists of $(1,0)$, $(0,1)$, and $(1,1)$; comparison with $v=(c,d)\in V_s$ gives $|\det(u,v)|\leq\max\{c,d,|c-d|\}\leq F_s=F_{r+s-2}$. The case $s=2$ is symmetric. For $r,s\geq3$, induct on $r+s$ and use Lemma 5.1 to write $u=A_0x$, $v=B_0y$, where $A_0,B_0\in\{L,Q\}$ and $x\in V_{r-1}$, $y\in V_{s-1}$. If $A_0=B_0$, determinant invariance and induction give $F_{r+s-4}\leq F_{r+s-2}$. If they differ,

$$
\det(Lx,Qy)=-(ac+bc+bd),\qquad
\det(Qx,Ly)=ac+ad+bd,
$$

for $x=(a,b)$ and $y=(c,d)$. Lemma 5.2 with budgets $r-1,s-1$ then gives $F_{r+s-2}$. This completes the induction for the same-type row.

For distinct $N,M,P$ types, the signed forms in Appendix A are the negatives of $ac+ad+bd$ or $ac+bc+bd$, so Lemma 5.2 gives $F_{r+s}$. The $N,L$ form is the negative of $2ac+ad+bc+bd$, and the $M,L$ form is the negative of $ac+2bc+bd$; both are bounded by $F_{r+s+1}$. Finally, $Lv\in V_{s+1}$ by Lemma 5.1. The already proved same-type bound applied to $u$ and $Lv$ gives $|\det(Pu,Lv)|\leq F_{r+s-1}$; reversing the pair changes only the sign. These are all unordered typed pairs.

For the sharp $N,P$ and $N,L$ rows choose the alternating rays

$$
(F_r,F_{r-1})\in V_r,\qquad
(F_{s-1},F_s),(F_s,F_{s-1})\in V_s.
$$

Their determinants are $F_{r+s}$ and $F_{r+s+1}$ by the Fibonacci addition identities. $\square$

### Lemma 5.4 (typed registry decompositions)

The cumulative and one-step guard registries are
$$
\begin{aligned}
U_{\leq k}&=N(V_k)\cup M(V_{k-1})\cup P(V_k)
& &(k\geq2),\\
U_k^{\mathrm{guard}}&=N(V_k)\cup M(V_k)\cup P(V_k)\cup L(V_k)
& &(k\geq1).
\end{aligned}
$$

**Proof.** The arcs $(-\infty,-1)$, $(-1,0)$, and $(0,\infty)$ are the interiors of the $N$, $M$, and $P$ images of the positive base arc. A one-anchor path has at most $k$ edges. In a both-anchor patch the three side budgets are positive and sum to at most $k+1$, so each is at most $k-1$. Nesting from Lemma 5.1 gives the first containment. The exterior registries $N(V_k)$ and $P(V_k)$ occur in one-anchor patches. For $M(V_{k-1})$, place a $(k-1)$-edge path on the middle side of the base triangle and leave the exterior sides as base edges. Theorem 2 makes these configurations reachable.

A frontier step starts from exact deficit $k$ with one anchor. Its non-base path has $k$ edges. In the three rows of Lemma 3.2 the label acts on that path by $R\circ P=M$, $S\circ N=L$, or $R^{-1}\circ N=M$ projectively. As the source paths range over all positive $k$-edge paths of their types, these images give exactly $M(V_k)\cup L(V_k)$. Adjoining infinity adds no cusp outside the cumulative registry. This proves the guard equality, including $k=1$, where the cumulative registry is $\{\infty,-1,0\}$. $\square$

### Theorem 4 (unified Fibonacci envelope)

For every $k\geq1$,

$$
H_k=F_{k+1},\qquad
M_k^{\mathrm{internal}}=F_k,\qquad
M_k^{\mathrm{global}}=F_{2k},\qquad
M_k^{\mathrm{guard}}=F_{2k+1}.
$$

**Proof.** For $k=1$, the two base states have cumulative cusp registry $\{\infty,-1,0\}$, and their guard registry adds $1$. The four extrema are respectively $1,1,1,2$, as asserted. Assume henceforth that $k\geq2$. Lemma 5.3 and the first registry decomposition of Lemma 5.4 give $H_k\leq F_{k+1}$. Equality is attained by

$$
x_k=N(F_k/F_{k-1})=-F_{k+1}/F_k.
$$

The attaining corner of Lemma 5.2 lies on a $k$-edge path, so $x_k$ occurs in an exact deficit-$k$ one-anchor state.

Consider a state at deficit $1\leq j\leq k$. In a one-anchor state, Lemma 5.3 gives the internal bound $F_j$ on the single path. In a both-anchor state this bound also applies to pairs on the same side. For different sides of budgets $r,s$, the third side uses at least one edge, so $r+s\leq j$. The distinct-arc forms of Lemma 5.2 give the bound $F_{r+s}\leq F_j$, also for a one-edge side. The pair $0,F_k/F_{k-1}$ on the positive attaining path gives $F_k$.

For the global registry, Lemma 5.4 gives exterior budgets $k,k$ and middle budget $k-1$. The largest typed bound in Lemma 5.3 is therefore $F_{2k}$, for the $N,P$ pair. When $k=2$, the middle registry $M(V_1)=\{-1,0\}$ already lies in the exterior registries, so no same-type bound at budget one is needed. The global bound is attained by

$$
x_k=(-F_{k+1},F_k),\qquad y_k=(F_{k-1},F_k),
$$

because

$$
|\det(x_k,y_k)|
=F_k(F_{k+1}+F_{k-1})=F_{2k}.
$$

Finally, the guard decomposition has four budget-$k$ typed registries. Lemma 5.3 bounds every pair by $F_{2k+1}$; the largest determinant bound occurs in the $N,L$ or $M,L$ row. The $N,L$ pair

$$
x_k=(-F_{k+1},F_k),\qquad z_k=(F_k,F_{k+1})
$$

attains the bound since

$$
|\det(x_k,z_k)|=F_{k+1}^2+F_k^2=F_{2k+1}.
$$

This completes the $k\geq2$ case. $\square$

## 6. Finite-Field Stabilization

Set $\Phi_{a,\mathbb Q}=\Phi_a$ and $\mathcal C_{\leq k}^{(\mathbb Q)}=\mathcal C_{\leq k}$. For $K\in\{\mathbb Q,F_q\}$, the graph $\mathcal G_{\leq k}^{(K)}$ has vertices $\mathcal C_{\leq k}^{(K)}$, graded by deficit, and retains the edges

$$
\mathcal G_{\leq k}^{(K)}
=\left\{
D\xrightarrow{\ a\ }\Phi_{a,K}(D):
D,\Phi_{a,K}(D)\in\mathcal C_{\leq k}^{(K)},\ a\in\mathcal A
\right\}.
$$

Write $\operatorname{red}_p(x)$ for reduction of a primitive cusp and $\operatorname{red}_p^{\rm proj}(X)$ for its pointwise image on a projective cusp set. The reduction on defect states deletes infinity:

$$
\operatorname{red}_p(D)=\operatorname{red}_p^{\rm proj}(D)\setminus\{\infty\}.
$$

![Cross-state and internal collisions. The guarded bound excludes both; the sharp graph criterion tests internal collisions through the first outgoing layer.](../../figures/paper22/fig2_old_new_stabilization.png)

### Lemma 6.1 (reduction commutes with every transition)

For every prime $p$, every finite rational state $D$, and every label $a\in\mathcal A$,

$$
\operatorname{red}_p\bigl(\Phi_a(D)\bigr)
=\Phi_{a,F_p}\bigl(\operatorname{red}_p(D)\bigr).
$$

**Proof.** Reduction of a primitive vector commutes with the projective action of a determinant-one integral matrix. Apply this before deleting infinity:

$$
\operatorname{red}_p^{\rm proj}(a\widehat D)
=\bar a\bigl(\operatorname{red}_p^{\rm proj}(\widehat D)\bigr).
$$

Here $\operatorname{red}_p^{\rm proj}(\widehat D)=\operatorname{red}_p(D)\cup\{\infty\}$. Deleting infinity on both sides now gives the claim. $\square$

### Lemma 6.2 (same-level transport to infinity)

Let $D$ be a reachable rational state, and let $x\in\widehat D$. Then there is a finite labelled path, starting at $D$ and preserving deficit at every step, whose composite modular action sends $x$ to $\infty$.

**Proof.** The claim is immediate if $D=\varnothing$ or $x=\infty$. Otherwise let $w=a_d\cdots a_1$ be a generating word for $D$. Expanding the hatted update $\widehat{\Phi_a(E)}=a\widehat E\cup\{\infty\}$ gives

$$
\widehat D
=\{\infty,\,a_d\infty,\,a_da_{d-1}\infty,\,\ldots,\,a_d\cdots a_1\infty\}.
$$

Apply the inverse letters $a_d^{-1},\ldots,a_1^{-1}$, which are still in $\mathcal A$. The pole $a_d\infty$ of the first inverse letter lies in $D$, so Lemma 2.3 gives the new hatted state $a_d^{-1}\widehat D$. This contains the suffix orbit of $a_{d-1}\cdots a_1$, including the pole of the next inverse letter. Repeating this argument keeps every step at the same deficit. If $x=a_d\cdots a_i\infty$, the first $d-i+1$ inverse letters send it to infinity. $\square$

### Lemma 6.3 (internal injectivity implies state injectivity)

Fix $k\geq1$ and a prime $p$. Suppose that reduction modulo $p$ is injective on $\widehat D$ for every reachable rational state $D$ of deficit at most $k+1$. Then reduction is injective on $\mathcal C_{\leq k}$.

**Proof.** Let $B,C\in\mathcal C_{\leq k}$ satisfy $\operatorname{red}_p(B)=\operatorname{red}_p(C)$. Internal injectivity gives $|B|=|C|$. If $B=\varnothing$, then $C=\varnothing$. Otherwise choose $x\in B$. Lemma 6.2 supplies a same-level path from $B$ whose composite action $g$ sends $x$ to $\infty$. Apply the same labelled path to $C$.

Lemma 6.1 keeps the two reduced states equal after every letter. Suppose the path on $C$ first increased the deficit. The successor would then have deficit at most $k+1$. Internal injectivity would preserve that increase after reduction. The corresponding step on $B$ does not increase the deficit, and the reduced states agree, a contradiction. The path on $C$ is therefore same-level throughout. Lemma 2.3 then identifies the final hatted state with $g\widehat C$. Since $gx=\infty$ and $g$ is injective, $x\in\widehat C$. As $x$ is finite, $x\in C$. Hence $B\subseteq C$, and equal cardinalities give $B=C$. $\square$

### Lemma 6.4 (internal determinants are positive Farey coordinates)

For every $j\geq1$,

$$
\mathscr I_j
:=\bigcup_{D\in\mathcal C_{\leq j}}
\bigl\{|\det(v_x,v_y)|:x,y\in\widehat D,\ x\neq y\bigr\}
$$

equals the set of denominators of finite cusps occurring in states of deficit at most $j$. It also equals

$$
\mathscr I_j
=\{a>0:(a,b)\in V_j\}
\cup
\{b>0:(a,b)\in V_j\}.
$$

In particular $\max\mathscr I_j=F_j$.

**Proof.** The pair $(\infty,z)$ contributes the denominator of any finite cusp $z$. Conversely, let $x,y\in\widehat D$ be distinct, with $D$ reachable of deficit at most $j$. Lemma 6.2 supplies a same-level path sending $x$ to $\infty$. The composite matrix lies in $\operatorname{SL}_2(\mathbb Z)$ and preserves absolute determinants, so $|\det(v_x,v_y)|$ equals the denominator of the image of $y$. That image is a finite cusp of a reachable state of the same deficit.

For $j=1$, both descriptions give $\{1\}$. For $j\geq2$, use the cumulative decomposition of Lemma 5.4. The $P$ and $N$ images of $V_j$ realize the positive coordinates $b$ and $a$ as denominators. The remaining $M$ image of $V_{j-1}$ contributes $a+b$, which already occurs in $L(a,b)=(a,a+b)\in V_j$. This proves both inclusions. The bound and attainment in Lemma 5.2 give $\max\mathscr I_j=F_j$. $\square$

Define the bad primes through deficit $k$ by

$$
\mathscr B_k
=\{p\text{ prime}:p\text{ divides some element of }\mathscr I_{k+1}\}.
$$

### Theorem 5 (exact finite-field stabilization)

For every $k\geq1$ and every finite field $F_q$ of characteristic $p$, reduction induces a deficit-preserving labelled graph isomorphism

$$
\operatorname{red}_p:
\mathcal G_{\leq k}^{(\mathbb Q)}
\xrightarrow{\ \cong\ }
\mathcal G_{\leq k}^{(F_q)}
$$

if and only if $p\notin\mathscr B_k$. In particular,

$$
|\mathcal C_j^{(F_q)}|=|\mathcal C_j|
\qquad(0\leq j\leq k).
$$

Equivalently, $p\in\mathscr B_k$ if and only if $p$ divides a positive coordinate of some vector in $V_{k+1}$.

**Proof.** First suppose $p\notin\mathscr B_k$. Then no state of deficit at most $k+1$ has an internal collision, so Lemma 6.3 makes reduction injective on $\mathcal C_{\leq k}$. If $D$ has deficit $k$ and $\Phi_a(D)$ has deficit $k+1$, the same internal injectivity keeps the reduced successor at deficit $k+1$. Lemma 6.1 therefore matches every rational labelled edge with the corresponding finite-field edge, and no frontier edge folds back into range.

The cardinality formula of Section 2.2 remains valid over $F_p$, so finite-field deficit is nondecreasing. Every finite-field path that ends at deficit at most $k$ stays in range. Induct along such a path. The empty state lifts. If the current finite-field state is the reduction of a unique rational state $D$ of deficit at most $k$, the next in-range successor is the reduction of $\Phi_a(D)$, and that rational successor still has deficit at most $k$. Hence every in-range finite-field state has a unique rational lift, and the labelled edges correspond. Section 2.2 places every reachable cusp of $F_q$ in $\mathbb P^1(F_p)$, so the same graph is obtained over $F_q$.

Conversely, let $D$ of deficit at most $k+1$ have an internal collision, so $|\operatorname{red}_p(D)|<|D|$. If $|D|\leq k$, this contradicts deficit preservation. Otherwise, take any word reaching $D$. By Lemma 6.1 its reduced path ends at $\operatorname{red}_p(D)$, whose deficit is at most $k$. Nondecreasing finite-field deficit keeps the whole reduced path in range. The first rational step from deficit $k$ to $k+1$ is then an in-range labelled edge after reduction but not before. Thus reduction cannot be a deficit-preserving graph isomorphism.

The equivalent coordinate criterion is Lemma 6.4 applied to $j=k+1$. $\square$

### Corollary 6 (Fibonacci sufficient bound)

If $p>F_{k+1}$, then

$$
\operatorname{red}_p:
\mathcal G_{\leq k}^{(\mathbb Q)}
\xrightarrow{\ \cong\ }
\mathcal G_{\leq k}^{(F_q)}.
$$

**Proof.** Lemma 6.4 gives $\max\mathscr I_{k+1}=F_{k+1}$. A prime larger than $F_{k+1}$ divides no element of $\mathscr I_{k+1}$, so $p\notin\mathscr B_k$. Theorem 5 applies. $\square$

The older guard bound $p>F_{2k+1}$ ensures injectivity on the entire guarded registry. Theorem 5 needs only the internal spectrum, computed by the positive-ray recursion of Lemma 5.1.

## 7. Exact low-deficit records

### Low-deficit stability

Exact transition closure through deficit eight gives the layer counts

$$
(|\mathcal C_0|,\ldots,|\mathcal C_8|)
=(1,2,3,7,19,56,174,561,1859).
$$

The cumulative registry contains 320 primitive cusps and has maximum global determinant $987$; the one-step guarded registry contains 448 cusps and has maximum determinant $1597$. At $p=23$ the cusps $2/5$ and $5$ collide, with determinant $-23$. They occur in different retained states, and every state of deficit at most $8$ remains internally injective. The prime $23$ nevertheless belongs to $\mathscr B_8$: sixteen deficit-$9$ frontier states have internal collisions and fold back into range.

### Sharp stabilization

The positive-coordinate recursion computes $\mathscr I_{k+1}$ and $\mathscr B_k$ through $k=12$. Transition closure checks the internal spectra through deficit $10$ and checks the labelled graph criterion for every prime up to the guard bound at cutoffs $k\leq8$.

| $k$ | $F_{k+1}$ | $F_{2k+1}$ | largest prime in $\mathscr B_k$ | $\lvert\mathscr B_k\rvert$ |
|---:|---:|---:|---:|---:|
| $1$ | $1$ | $2$ | none | $0$ |
| $2$ | $2$ | $5$ | $2$ | $1$ |
| $3$ | $3$ | $13$ | $3$ | $2$ |
| $4$ | $5$ | $34$ | $5$ | $3$ |
| $5$ | $8$ | $89$ | $7$ | $4$ |
| $6$ | $13$ | $233$ | $13$ | $6$ |
| $7$ | $21$ | $610$ | $19$ | $8$ |
| $8$ | $34$ | $1597$ | $31$ | $11$ |
| $9$ | $55$ | $4181$ | $47$ | $15$ |
| $10$ | $89$ | $10946$ | $89$ | $23$ |
| $11$ | $144$ | $28657$ | $131$ | $30$ |
| $12$ | $233$ | $75025$ | $233$ | $46$ |

At $k=8$, the prime $37>F_9=34$ preserves the labelled graph and its $2{,}682$ retained states. The cumulative registry has $320$ cusps but $\mathbb P^1(\mathbb F_{37})$ has only $38$ points. Thus even this stable reduction identifies distinct cusps in the union.

At $k=9$, one has $F_{10}=55$, but $53$ divides no positive coordinate of $V_{10}$. Thus $53\notin\mathscr B_9$, and characteristic $53$ is already stable. The exact boundary is the bad-prime set, not the largest internal determinant alone.

### Deficit-ten Farey-Catalan comparison

The anchored-boundary enumeration and transition closure give the same vertex sets through $k=10$. The layer counts extend the deficit-eight list by $6{,}292$ and $21{,}658$, in agreement with Corollary 3. The finite comparison also checks the four Fibonacci extrema and same-level component profiles at $k=5,6$.

## 8. Random deficit growth

For a uniform word of length $d$, let $D_w$ be the rational defect state reached from the empty set. With the generic nonzero-route count of Paper XXI \cite{paper21},
$$
\mathbb E\lvert D_w\rvert
=\frac{N_d^{\mathrm{gen}}}{3^d}-2.
$$

**Proof.** Write $g_j=a_j\cdots a_1$ with $g_0=\mathrm{id}$. Rewriting the suffix orbit of Lemma 6.2 through these prefix maps gives
$$
\widehat D_w
=g_d\bigl\{g_j^{-1}(\infty):0\leq j\leq d\bigr\}.
$$
Therefore $|\widehat D_w|=c(w)$, the number of distinct prefix poles, and $|D_w|=c(w)-1$. Proposition 3.2 of \cite{paper21} gives $N_d^{\mathrm{gen}}=\sum_{|w|=d}(c(w)+1)$. Averaging over the $3^d$ words proves the identity. $\square$

Substituting the two-term expansion of Corollary 7.6 in \cite{paper21} gives
$$
\mathbb E\lvert D_w\rvert
=\frac5{54}d+\frac{313}{108}+O\left(\left(\frac{200}{201}\right)^d\right).
$$
The escape probability $5/54$ of \cite{paper21} is therefore the asymptotic mean rate at which a word creates new prefix poles.

## 9. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite) provides Lean sources, a statement map, and replay instructions under `experiments/paper22/`. The replay checks the finite computations of Section 7. The Lean companion covers the arithmetic bounds, Catalan identities, and local reduction criterion; the geometric classification and the identification of the internal spectrum are proved here.

## 10. Conclusion

At fixed deficit, the Farey patch records which states and transitions can occur. For reduction, only coincidences inside those states and their outgoing frontier matter. At fixed word length, the same evolution is measured instead by the pole set, whose mean growth is governed by escape from infinity.

## Appendix A: Complete finite typed determinant table

For $u=(a,b)$ and $v=(c,d)$, the following table lists every unordered typed pair used in Lemma 5.3. The matrix column is $T^{-1}U$; the last column is the signed determinant before taking its absolute value.

| pair | bridge | signed determinant |
|---|---|---|
| $N,N$ | $I$ | $ad-bc$ |
| $M,M$ | $I$ | $ad-bc$ |
| $P,P$ | $I$ | $ad-bc$ |
| $L,L$ | $I$ | $ad-bc$ |
| $N,M$ | $B_{N,M}$ | $-ac-bc-bd$ |
| $N,P$ | $B_{N,P}$ | $-ac-ad-bd$ |
| $M,P$ | $B_{M,P}$ | $-ac-bc-bd$ |
| $N,L$ | $B_{N,L}$ | $-2ac-ad-bc-bd$ |
| $M,L$ | $B_{M,L}$ | $-ac-2bc-bd$ |
| $P,L$ | $B_{P,L}$ | $ac+ad-bc$ |

The nonidentity bridge matrices are

$$
\begin{aligned}
B_{N,M}=B_{M,P}&=\begin{pmatrix}1&1\\-1&0\end{pmatrix}, &
B_{N,P}&=\begin{pmatrix}0&1\\-1&-1\end{pmatrix},\\
B_{N,L}&=\begin{pmatrix}1&1\\-2&-1\end{pmatrix}, &
B_{M,L}&=\begin{pmatrix}2&1\\-1&0\end{pmatrix},\\
B_{P,L}&=\begin{pmatrix}1&0\\1&1\end{pmatrix}.&&
\end{aligned}
$$

The reversed ordered pair has the same absolute determinant, so the table exhausts the ordered pairs in $\{N,M,P,L\}^2$ up to symmetry. Lemma 5.2 bounds its nonnegative forms at every depth; the same-type and $P,L$ cases are handled by the $L/Q$ recursion in Lemma 5.3.
