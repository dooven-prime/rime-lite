# Symmetry-Reduced Moment Reconstruction of Geodesic Distributions in Marked Cayley Quotients

**WuJun Chen**

Independent Researcher

## Abstract

Let a finite group and a quotient carry the same finite marked generating
alphabet. For a conjugacy orbit in the kernel, the ordinary twisted trace
determines the sum of exact-length word counts over that orbit, but need not
determine the counts at named endpoints. We use tensor products restricted
to common starting and ending vertices to obtain mixed moments of the
counts at several lengths. If the orbit has \(n\) elements and every
candidate profile has at most \(r\) distinct values, moments of positive
total degree at most \(\min(n,2r-1)\) determine the unlabelled joint
histogram of any finite count prefix. Cumulative counts give a direct
reconstruction of the joint distribution of distance and shortest-word
multiplicity. For the elementary marked alphabet on adjacent
\(\mathrm{SL}_2(\mathbb Z/3^j\mathbb Z)\) quotients, the shallow adjoint
action and mark symmetries give a uniform degree-five bound. For
the split orbit's fixed weights \(8,2,2\), four moments are necessary
and sufficient over the reals, but three are necessary and sufficient
over the rationals and over the integers. The strict drop follows
from the rational points of an elliptic curve and gives a uniform
degree-three bound for marked count profiles. Even all mixed
moments can fail to determine a named endpoint's shortest-word
multiplicity.

**Keywords:** marked Cayley graph; twisted trace; conjugacy orbit;
word metric; sparse moments; geodesic multiplicity

## 1. Introduction

The distance to a group element is the first length at which its marked
word count is positive. The number of shortest words is the value of the
count at that length. Conjugacy averaging affects these two quantities
differently. In the four-mark Cayley graph of
\(\mathrm{SL}_2(\mathbb Z/81\mathbb Z)\), every adjacent-kernel conjugacy
orbit has constant distance. Nevertheless, in each nonidentity orbit
the shortest-word multiplicity varies. On a nonzero nilpotent orbit,
for instance, all four elements have distance \(20\), and the
multiplicities are \(8,8,12,12\).

This paper asks what additional observations recover without restoring
endpoint names. The ordinary twisted trace determines the orbit sum
at each length. Keeping several marked words with a common endpoint
gives higher moments, and allowing their lengths to differ gives mixed
moments. These recover a multiset of count vectors, including the
association between lengths within each vector. In a congruence tower,
the same symmetries that limit variation of the word metric can also
reduce the moment degree required for this recovery.

The sharp distinction comes from the coefficient domain. We first
restrict the support, then retain the symmetry-class weights,
and finally restrict the allowable values. If \(D_K(8,2,2)\) denotes
the least number of initial moments that determine a histogram with
these weights and values in \(K\), then Appendix A gives

$$
D_{\mathbb Q}(8,2,2)=D_{\mathbb Z}(8,2,2)=3
<D_{\mathbb R}(8,2,2)=4.
$$

The rational-point argument excludes collisions without any bound on
the values. For actual marked word counts it gives sufficiency in
degree three; the abstract lower bounds do not decide necessity in
that smaller candidate class.

Spectra and local multiplicities obtained from regular partitions, and
the representation-theoretic analysis of graph lifts, provide related
contexts [1, 2]. The finite moment argument
uses classical Newton identities and the Vandermonde uniqueness
underlying Prony-type reconstruction [3]. Here the data
are specified integer traces with a same-endpoint constraint. The
objects reconstructed are distributions of literal marked-word counts
on a conjugacy orbit, rather than eigenvalues of the quotient graph.

## 2. Marked Words and Twisted Traces

Let \(q:G\twoheadrightarrow H\) be a surjection of finite groups and
let \(\mathcal A\) be a finite nonempty alphabet of size \(d\). Its
values \(s_a\in G\) generate \(G\), and an inverse permutation of the
marks takes \(s_a\) to \(s_a^{-1}\). Words act by right multiplication
in their written order. In \(H\) the same marks have values \(q(s_a)\).
Equal values and identity loops do not identify marks.

Let \(c_L(g)\) count the words of length \(L\) with value \(g\), including
the empty word at \(L=0\). Write \(\ell(g)=\min\{L:c_L(g)>0\}\) and
\(M(g)=c_{\ell(g)}(g)\). For the integer adjacency matrix
\(A(x,y)=\#\{a:x s_a=y\}\), one has \(A^L(x,y)=c_L(x^{-1}y)\).
We study a single \(G\)-conjugacy orbit \(O\) inside \(\ker q\); the
trace and reconstruction statements apply to any conjugacy orbit
of \(G\). Write \(h^G\) for the orbit of \(h\), \(C_G(h)\) for its
centralizer, and \(L_h f(x)=f(h^{-1}x)\) for left translation.

**Theorem 2.1 (resolution of the ordinary trace).** For every \(h\in G\)
and \(L\ge0\),

$$
\operatorname{tr}(A^L L_h)=|C_G(h)|\sum_{g\in h^G}c_L(g).
\tag{2.1}
$$

For a fixed named group these traces are equivalent to the orbit sums.
The least \(L\ge0\) with \(\operatorname{tr}(A^L L_h)>0\) is
\(\min_{g\in h^G}\ell(g)\).

*Proof.* The diagonal of \(A^L L_h\) at \(x\) is
\(A^L(x,hx)=c_L(x^{-1}hx)\). If \(s^{-1}hs=g\), the conjugators \(x\)
with \(x^{-1}hx=g\) form the coset \(C_G(h)s\). Each orbit element
therefore occurs the same positive number of times. Dividing by that
number recovers the orbit sum. The last claim follows from
nonnegativity of the counts. \(\square\)

For \(k\ge1\), let \(D_k e_x=e_{(x,\ldots,x)}\) embed the vertex basis
in the tuple space indexed by \(G^k\). For an ordered list
\(\lambda=(L_1,\ldots,L_k)\) of lengths, with repetition allowed, put

$$
T_\lambda(h)=
\operatorname{tr}\!\left[D_k^{\mathsf T}
  (A^{L_1}\otimes\cdots\otimes A^{L_k})D_k L_h\right].
\tag{2.2}
$$

**Proposition 2.2 (same-endpoint mixed trace).** For \(O=h^G\),

$$
\frac{T_\lambda(h)}{|C_G(h)|}=\sum_{g\in O}\prod_{i=1}^k c_{L_i}(g).
\tag{2.3}
$$

*Proof.* The \((x,y)\)-entry after the two diagonal restrictions is
\(\prod_i A^{L_i}(x,y)\). The factors describe independent words;
the restriction identifies only their starting vertices and their
ending vertices. The diagonal after multiplication by \(L_h\)
is thus \(\prod_i c_{L_i}(x^{-1}hx)\). The same coset count as in
Theorem 2.1 gives (2.3). \(\square\)

For equal lengths, the tuple matrix is
\((A^{\otimes k})^L=(A^L)^{\otimes k}\). Restricting to the diagonal
*before* taking powers would instead require synchronization at every
step and would describe a different observation. We call \(k\)
the total degree; it counts the factors in (2.3).

## 3. Shallow Conjugation and Cost Variation

**Theorem 3.1 (projected conjugator bound).** Suppose
\(\pi:G\twoheadrightarrow P\) is a marked quotient through which the
conjugation action on an orbit \(O\) factors. For \(g,h\in O\), let
\(d_\pi(g,h)\) be the least word length in \(P\) of an element sending
\(g\) to \(h\). Then

$$
|\ell(g)-\ell(h)|\le 2d_\pi(g,h).
\tag{3.1}
$$

*Proof.* Read a shortest projected conjugator word in \(G\), obtaining
an element \(u\) with \(\ell(u)\le d_\pi(g,h)\). By factorization,
\(ugu^{-1}=h\). Concatenate the word for \(u\), a shortest word for
\(g\), and the inverse word for \(u\). This proves
\(\ell(h)\le\ell(g)+2d_\pi(g,h)\). The inverse conjugation gives the
other inequality. \(\square\)

In particular, the error of replacing every distance by the orbit
minimum is at most twice the diameter of this projected orbit graph.
There is a refinement when additional transformations preserve word
length. Give each such edge cost zero and each edge of marked
conjugation cost one. Summing (3.1) along a path gives twice the
weighted path distance as an upper bound. One may use paths leaving
the ordinary conjugacy orbit, provided their free edges do preserve
cost and the comparison is made between the prescribed endpoints.

For the congruence examples write \(G_j=\mathrm{SL}_2(\mathbb Z/p^j
\mathbb Z)\), with \(p\) odd. Use the marks \(U,U^{-1},V,V^{-1}\), where

$$
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
V=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

These generate at every depth: their powers give all elementary row
additions over the residue ring. A determinant-one matrix has a unit
in its first column. A signed row exchange and row additions reduce it
to a diagonal \(\operatorname{diag}(a,a^{-1})\). Writing the
transvections as \(U(t),V(t)\), the product \(U(a)V(-a^{-1})U(a)\)
is \(\left(\begin{smallmatrix}0&a\\-a^{-1}&0\end{smallmatrix}\right)\).
Multiplying by the inverse of the same product for \(a=1\) gives the
diagonal. Generation also proves surjectivity of all reductions.

For \(1\le i<j\), an element of the kernel of \(G_j\to G_i\) is
\(g=I+p^i X\bmod p^j\). Since
\(s g s^{-1}=I+p^i sXs^{-1}\), the action factors through
\(G_{j-i}\). Thus the cost oscillation on each of these orbits is
bounded by \(2\operatorname{diam}(G_{j-i})\), with (3.1) providing
the sharper pairwise bound. In an adjacent layer the action
depends only on reduction modulo \(p\).

More explicitly, put \(K_j=\ker(G_j\to G_{j-1})\) for \(j\ge2\).
There is an additive chart

$$
\theta_j(a,b,c)=I+p^{j-1}X(a,b,c),\qquad
X(a,b,c)=\begin{pmatrix}a&b\\c&-a\end{pmatrix},\quad
(a,b,c)\in\mathbb F_p^3.
\tag{3.2}
$$

The entries of \(X\) are unique modulo \(p\). The square of \(p^{j-1}\)
vanishes modulo \(p^j\), so determinant one is exactly the trace-zero
condition and multiplication of these kernel elements adds
the tangents. Conjugation on (3.2) is the adjoint action of \(G_1\).
This gives an abelian kernel with noncentral placement in \(G_j\).

## 4. Finite Moments on an Orbit

Let a histogram of real values be given by \(n\) positions, counted with
multiplicity, and write \(P_k\) for its \(k\)-th power sum. Its mass
\(P_0=n\) is known. Coincident values combine into one support point;
zero is not discarded.

**Theorem 4.1 (two sufficient moment bounds).** The first \(n\)
positive moments determine the histogram. Among histograms on \(n\)
positions each having at most \(r\) distinct values, the first
\(\min(n,2r-1)\) positive moments suffice.

*Proof.* Newton's identities, with \(e_0=1\), determine the elementary
symmetric functions by

$$
k e_k=\sum_{s=1}^k(-1)^{s-1}e_{k-s}P_s .
$$

These are the signed coefficients of the monic polynomial whose
roots are the entries, with multiplicity. This proves the first bound.

For the second, take the difference of two candidate histograms with
equal moments of orders \(0,\ldots,2r-1\). Its support is contained in
the union of the two supports, with distinct values
\(t_1,\ldots,t_m\), where \(m\le2r\). The first \(m\) equalities give
\(\sum_i u_i t_i^k=0\) for \(0\le k<m\), where \(u_i\) are the
difference weights. The Vandermonde determinant
\(\prod_{i<j}(t_j-t_i)\) is nonzero, so every \(u_i=0\).
Use whichever bound is smaller. \(\square\)

At a fixed length, Proposition 2.2 with equal lengths gives the
moments in Theorem 4.1. In particular, at the first positive order
of (2.1), the zero root counts unreached elements of the orbit.
Positive roots are the shortest-word multiplicities of those
already reached. If a group of transformations preserves every
count and its classes meet \(O\) in \(r\) nonempty parts, the count
is constant on each part. This gives the support bound; the
candidate profiles must satisfy it as well. The part sizes, when
known, can give a stronger bound than the number of parts alone.

## 5. Joint Reconstruction

In this section candidate count profiles are nonnegative integer
profiles with the same known alphabet size \(d\), or with the same
digit bounds \(c_t\le d^t\). Write \(C_L(g)=\sum_{t=0}^L c_t(g)\), with
\(C_{-1}=0\). Define the
distance and shortest-word multiplicity distribution by

$$
H_O(L,m)=\#\{g\in O:\ell(g)=L,\ M(g)=m\},\qquad m>0 .
$$

Exact-length counts can vanish after a vertex has been reached.
Cumulative counts avoid that issue: \(C_L>0\) exactly when
\(\ell\le L\). Thus if \(Z_L\) is the number of zero entries of \(C_L\)
on \(O\), then \(Z_{L-1}-Z_L\) is the number of elements at distance
\(L\). A single-length cumulative histogram at each cutoff suffices
for the distance marginal. For the joint distribution, the required
comparison is between the two counts **at the same endpoint**:

$$
H_O(L,m)=\#\{g\in O:(C_L(g),C_{L-1}(g))=(m,0)\}.
\tag{5.1}
$$

**Theorem 5.1 (joint geodesic distribution).** Fix an orbit of size
\(n\). At each \(L\), suppose the joint cumulative profile has at most
\(r\) distinct pairs, and restrict the candidate profiles by the same
bound. Mixed moments of \(C_L,C_{L-1}\) of positive total degree at
most \(\min(n,2r-1)\) determine \(H_O(L,\cdot)\).

*Proof.* Choose \(b=1+\sum_{t=0}^L d^t\). Every current count is
in \([0,b)\), so \(X=C_L+bC_{L-1}\) encodes the pair injectively.
Its power sum of order \(k\) is

$$
\sum_{t=0}^k \binom{k}{t} b^t
   \sum_{g\in O} C_L(g)^{k-t}C_{L-1}(g)^t .
\tag{5.2}
$$

The support bound holds for the encoded values. Recover their
histogram by Theorem 4.1, take remainder and quotient at each
value, and apply (5.1). \(\square\)

The mixed moments in (5.2) are observable by using factors
\(\sum_{t=0}^L A^t\) and \(\sum_{t=0}^{L-1} A^t\) in the tuple matrix.
Equivalently, expand each factor and take a linear combination of
traces (2.2) of the same degree. The two marginal histograms
alone do not record which previous and current counts belong to the
same vertex. For instance, the lists of pairs
\((2,0),(2,1),(3,1)\) and \((2,1),(2,1),(3,0)\) have the same
marginals but give different multiplicities at the new hit. These
are integer profiles illustrating the data requirement, not a
realizability assertion for the fixed congruence marks.

**Theorem 5.2 (full count prefixes).** For any finite budget \(B\),
let \(\mathbf c_B(g)=(c_0(g),\ldots,c_B(g))\). If both the true and
candidate profiles have at most \(r\) distinct vectors on \(O\),
the traces (2.2) with lengths at most \(B\) and degree at most
\(\min(n,2r-1)\) determine the multiset of these vectors.

*Proof.* Choose \(b=1+d^B\) and encode each vector as
\(X_B=\sum_{i=0}^B b^i c_i\). The bounds \(0\le c_i\le d^i\)
give a digitwise inverse. Expanding \(X_B^k\) gives a sum over
ordered lists \((i_1,\ldots,i_k)\) of positions in the prefix.
The coefficient of the product with these positions is
\(b^{i_1+\cdots+i_k}\). Proposition 2.2 therefore gives the encoded
power sums. Apply Theorem 4.1 and decode. \(\square\)

**Corollary 5.3 (finite length cutoff).** For actual marked systems on
a fixed group \(G\) of order \(N\), the prefix histogram through
length \(2N-1\) determines the unlabelled multiset of entire count
sequences on \(O\). More precisely, when comparing two specified
candidate matrices \(A,A'\), the prefix need only run through length
\(D-1\), where \(D=\deg\operatorname{lcm}(\mu_A,\mu_{A'})\) and
\(\mu_A,\mu_{A'}\) are their minimal polynomials over \(\mathbb Q\).

*Proof.* Let \(P(T)=T^D+\sum_{i=0}^{D-1}p_iT^i\) be the common
annihilator given by this least common multiple. Multiplying
\(P(A)=0\) by \(A^L\) and taking a matrix entry gives
\(c_{L+D}=-\sum_{i=0}^{D-1}p_ic_{L+i}\). The same recurrence holds
for every endpoint in the second system. Hence a common prefix
of \(D\) terms has the same continuation in either system.
Equality of the two prefix multisets gives a matching with
multiplicity; each matched pair agrees at every length.
By Cayley--Hamilton, \(D\le 2N\), so the uniform cutoff does not
require knowing either minimal polynomial. \(\square\)

In Theorem 5.2 the orbit support controls the total degree of the
mixed moments. For actual word counts, Corollary 5.3 separately
bounds the largest word length needed in those moments. For abstract
sequences with no shared recurrence bound, all prefix histograms
still determine the multiset of entire sequences: between any two
candidate multisets there are finitely many distinct sequences, and
a single finite prefix distinguishes all of them. That prefix
length need not be uniform over candidate pairs.

## 6. A Uniform Bound at Prime Three

Inversion preserves \(c_L\) by reversing and inverting the marked
word. Conjugation by
\(J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\)
and \(E=\operatorname{diag}(-1,1)\) permutes the four marks, so it
also preserves all counts. Here conjugation by \(E\) is an
automorphism of \(\mathrm{SL}_2\), even though \(E\) has determinant
\(-1\). On the tangents of (3.2) the three maps are

$$
(a,b,c)\mapsto(-a,-b,-c),\qquad
(a,b,c)\mapsto(-a,-c,-b),\qquad
(a,b,c)\mapsto(a,-b,-c).
\tag{6.1}
$$

These maps need not preserve each adjoint orbit individually. The
relevant parts of an adjoint orbit are the intersections with their
symmetry classes.

**Theorem 6.1 (uniform reconstruction at \(p=3\)).** For every
\(j\ge2\) and every conjugacy orbit in \(K_j\), degree at most five
suffices in Theorems 5.1 and 5.2 among candidates with at most three
distinct values for the encoded observation. Degree four suffices if,
on the split orbit, the candidate retains three classes of sizes
\(8,2,2\), and on the other orbits it has at most two values.
In both statements the bound is independent of \(j\) and of the
prefix budget.

*Proof.* On \(\mathbb F_3^3\), write \(\Delta=a^2+bc=-\det X\).
The adjoint transformation preserves \(\Delta\). For \(\Delta=1\),
the eigenvalues \(1,-1\) give an eigenbasis whose determinant can be
adjusted to one, so all these tangents are in a single orbit. For
\(\Delta=2\), the characteristic polynomial is irreducible; a cyclic
basis gives one \(\mathrm{GL}_2(\mathbb F_3)\)-orbit. The commuting
matrix \(I+X\) has determinant \(2\), so a
\(\mathrm{GL}_2\)-conjugator can be corrected to determinant one.
For nonzero \(\Delta=0\), choose \(v\) spanning the image and
choose \(w\) with \(\det(v,w)=1\). Then \(Xw=\alpha v\) with
\(\alpha\ne0\). A different such basis multiplies \(\alpha\) by an
inverse square, so there are two nilpotent orbits, exchanged by
negation.

For completeness, applying the three commuting involutions (6.1) to
the following representatives gives the symmetry-class sizes shown:

| \(\Delta\) | Representatives | Class sizes |
| --- | --- | --- |
| \(0\) | \((0,0,0),(0,0,1),(1,1,2)\) | \(1,4,4\) |
| \(1\) | \((0,1,1),(1,0,0),(1,0,1)\) | \(2,2,8\) |
| \(2\) | \((0,1,2),(1,1,1)\) | \(2,4\) |

The images in each row are disjoint and cover that row: the sizes
are obtained from the eight possible compositions in (6.1), and
the totals \(9,12,6\) exhaust the 27 tangents. Each nonzero
nilpotent symmetry class meets both nilpotent orbits in two
points, since negation pairs the points across the orbits. The
resulting orbit intersection sizes are \(1\), \(2,2\), \(2,4\),
and \(2,2,8\), respectively. The chart and the surjections to
\(G_1\) transport this calculation to every adjacent layer.

Any function of the full count sequence is constant on each of
these parts, because (6.1) preserves every count. In particular
each encoded profile has at most three values. Theorems 5.1
and 5.2 then give the five-degree bound. Outside the split orbit
the two-value bound gives at most three. On the split orbit,
Proposition A.1 replaces Theorem 4.1 in the two reconstruction
proofs, giving degree four when both candidates have weights
\(8,2,2\). \(\square\)

The equal weights on a nonzero nilpotent orbit allow a further local
improvement: divide the moments by two and use Newton's identities
on two entries. In particular if \(S=2(x+y)\) and \(Q=2(x^2+y^2)\)
at first hit, then \(S^2-2Q=8xy\). As the entries are nonnegative,
full coverage holds exactly when \(S^2>2Q\). On the nonsplit orbit,
the abstract assignments \((0,3)\) and \((4,1)\) for weights \(2,4\)
have equal first and second moments \(12,36\), but different
coverage and third moments. Thus the three-degree bound is sharp
for those abstract nonnegative assignments. The mod-\(3\) theorem
is a sufficient observation-degree bound; the number of distinct
mixed observations and the bit sizes of their values may grow
with the length budget. For actual marked systems on \(G_j\), these
same degree bounds recover the entire sequence histogram using
lengths at most \(2|G_j|-1\) by Corollary 5.3.

**Corollary 6.2 (integer three-degree bound).** In the fixed-weight
case of Theorem 6.1, if the candidate count profiles are integer
valued, total degree three suffices to recover both the unlabelled
count-prefix histogram and the joint geodesic distribution.

*Proof.* The packed values used in Theorems 5.1 and 5.2 are
integers. Their first three power sums are combinations of the
same-endpoint mixed moments of total degree at most three.
The same mod-\(3\) orbit partition applies at every depth
\(j\ge2\). On the split orbit, apply Proposition A.2 to the
packed values of weights \(8,2,2\). On the other orbits,
Theorem 4.1 with support at most two already gives degree at most
three. \(\square\)

For necessity among actual word counts, one must specify the
admissible marked alphabets, observed orbits and length budget.
A degree-two obstruction for prefix reconstruction would require
two such systems with the same sums \(\sum_{g\in O}c_L(g)\) and
the same sums \(\sum_{g\in O}c_L(g)c_{L'}(g)\) for every observed
orbit and all lengths and pairs of lengths in the budget, but
different unlabelled prefix histograms on the target orbit.
The scalar collision in Proposition A.2 does not establish this.

## 7. What Endpoint Averaging Cannot Recover

**Theorem 7.1 (invariance under conjugating the alphabet).** Let
\(\mathcal A'\) have the same named marks as \(\mathcal A\), with each
value replaced by \(s s_a s^{-1}\) for a fixed \(s\in G\). At every
length and every order, all the mixed traces (2.2) agree on the
same named \(h\) for the two systems. If some count sequence varies
on an orbit, a suitable choice of \(s\) changes the sequence at
a named endpoint while keeping these observations fixed.

*Proof.* The value of any literal word is conjugated by \(s\).
Thus \(c_L'(g)=c_L(s^{-1}gs)\) for every \(L\). This permutes the
whole sequences on each orbit by the same permutation, so every
sum of same-endpoint products in (2.3) is unchanged. If the
sequences at two conjugate elements differ, choose an \(s\)
taking the first to the second. \(\square\)

**Example 7.2 (distance loss modulo \(9\)).** The conjugate elements
\(V^3\) and \(UV^3U^{-1}\) have distances
\(3\) and \(5\), respectively. At length \(3\) the first has one
word and the second has none; the second has two words at
length \(5\). Hence the obstruction includes named distances.

**Example 7.3 (multiplicity loss at equal distance).** In modulus
\(81\), the tangent \((0,0,1)\) has its image under
\(U\)-conjugation at \((1,2,1)\). The two kernel elements
both have length \(20\), but their shortest-word multiplicities
are \(12\) and \(8\). Conjugating all the marks by \(U\)
leaves the full distance function unchanged on \(K_4\), since
each of its orbits is constant in distance. It changes the
multiplicity at the second named endpoint from \(8\) to \(12\).

These finite statements can be checked with the recurrence

$$
c_0(g)=\mathbf 1_{g=1},\qquad
c_{L+1}(g)=\sum_{a\in\mathcal A}c_L(gs_a^{-1}).
\tag{7.1}
$$

Alternatively, to count shortest words only, a breadth-first search
tallies the counts from all predecessors in the previous distance
layer. The modulus-\(81\) orbit data are:

| Orbit | Common distance | Shortest-word multiplicity : number of elements |
| --- | ---: | --- |
| Each nonzero nilpotent orbit | \(20\) | \(8:2,\ 12:2\) |
| Nonsplit orbit | \(17\) | \(10:4,\ 14:2\) |
| Split orbit | \(20\) | \(4:2,\ 10:8,\ 16:2\) |

The same table can be checked using a radius-half search. Fix the cut
at \(\lfloor\ell(g)/2\rfloor\). Both halves of a shortest word are
shortest for their respective values. If their values are \(a^{-1}\)
and \(b\) and \(g\in\ker q\), then \(q(a)=q(b)\). Conversely,
for such a pair with \(a^{-1}b=g\), choose shortest words for
\(a,b\) at the prescribed half lengths. Invert the first word and
concatenate it with the second. The fixed cut makes this a
bijection, so each eligible endpoint pair contributes \(M(a)M(b)\).
This also gives an exact check at modulus \(243\),
where the same uniform-distance but nonuniform-multiplicity
phenomenon occurs in every nonidentity orbit.

## 8. Conclusion

The recoverable objects are related by deterministic projections:

1. the complete count sequences at named endpoints;
2. the unlabelled multiset of sequences, retaining their cross-length associations;
3. the joint distribution of distance and shortest-word multiplicity;
4. the distance histogram;
5. the orbit minimum.

The arrows do not assert strict loss at every step in the fixed
\(\mathrm{SL}_2\) system. Ordinary twisted traces suffice for
the minimum, single-length cumulative moments recover the
distance histogram under a support bound, and same-endpoint mixed
moments recover the joint distribution and the finite-prefix
histograms. Conjugating the alphabet demonstrates loss of names
even with the full family of these mixed observations. Whether
distance variation or multiplicity variation persists at growing
depth is separate from these reconstruction theorems.

## Appendix A. The Fixed Weights \(8,2,2\)

**Proposition A.1.** For real values \(x,y,z\) with weights \(8,2,2\),
the first four positive moments determine \(x\) and the unordered
pair \(\{y,z\}\). Three moments are insufficient even for positive
real values.

*Proof.* Divide the masses by two and subtract the weighted mean,
which is determined by the first moment. Now \(4x+y+z=0\).
Write \(q_k=4x^k+y^k+z^k\). The first two moment equations give
\(y+z=-4x\) and \(yz=10x^2-q_2/2\). Expressing \(y^3+z^3\)
and \(y^4+z^4\) in their sum and product gives

$$
q_3=60x^3-6q_2x,\qquad
q_4=-180x^4+12q_2x^2+\frac{q_2^2}{2},\qquad q_2\ge12x^2.
\tag{A.1}
$$

The inequality is \((y-z)^2=2q_2-24x^2\ge0\).
If a second heavy value \(u\ne x\) has the same moments,
the cubic equation gives \(10(x^2+xu+u^2)=q_2\).
The fourth equation gives
\((x^2-u^2)(12q_2-180(x^2+u^2))=0\).
If \(x^2=u^2\), then \(u=-x\), so \(q_2=10x^2\) contradicts
the inequality in (A.1). Otherwise \(15(x^2+u^2)=q_2\),
and the cubic equation gives \(xu=q_2/30\). It follows that
\((x-u)^2=0\), again a contradiction. Hence \(x=u\), and
the sum and product determine the two light values up to order.

For the lower bound use
\((1,-2+\sqrt{29},-2-\sqrt{29})\) and
\((2,-4+\sqrt{11},-4-\sqrt{11})\).
They have the same normalized centered moments \(q_1=0\),
\(q_2=70\), and \(q_3=-360\), but different heavy values.
Adding \(10\) to every entry preserves the first three moment
equalities and makes both triples positive. \(\square\)

**Proposition A.2.** For rational values with the same weights
\(8,2,2\), the first three moments determine the heavy value
and the unordered pair of light values. Two moments are
insufficient even for positive integers.

*Proof.* Use the centering of Proposition A.1. Suppose the heavy
values \(x,u\) are distinct. The equality of cubic moments gives
\(q_2=10(x^2+xu+u^2)\) by (A.1). If the two light pairs are
\((y,z)\) and \((v,w)\), set \(s=(y-z)/2\) and \(t=(v-w)/2\).
The second moment identities give

$$
s^2=5u^2+5xu-x^2,\qquad t^2=5x^2+5xu-u^2 .
\tag{A.2}
$$

If \(x+u=0\), both squares equal \(-x^2\), contradicting
\(x\ne u\). Put \(k=(u-x)/(u+x)\), \(S=2s/(u+x)\), and
\(T=2t/(u+x)\). Then \(S^2=9+12k-k^2\) and \(T^2=9-12k-k^2\).
With \(a=(S+T)/2\), \(b=(S-T)/2\), we have
\(ab=6k\) and \(a^2+b^2=9-k^2\). Thus
\((a^2+36)(b^2+36)=1620\), and

$$
X=-\frac{a^2}{9},\qquad
Y=\frac{ab(a^2+36)}{162},\qquad
Y^2=X(X+1)(X-4).
\tag{A.3}
$$

Indeed, \(b^2(a^2+36)=36(9-a^2)\). Since \(k\ne0\),
both \(a,b\) are nonzero and \(0<a^2<9\). The point (A.3)
has \(-1<X<0\).

To rule it out, write \(E:Y^2=X^3-3X^2-4X\) and let
\(E':Y^2=X^3+6X^2+25X\) be the two-isogenous curve at
\((0,0)\). For \(Y^2=X^3+AX^2+BX\), the descent map
\(\alpha\) takes the square class of \(X\) at \(X\ne0\), the
class of \(B\) at \((0,0)\), and \(1\) at infinity.
Its image is represented by signed squarefree divisors of \(B\).
The two-isogeny formula
\(2^{\operatorname{rank}E(\mathbb Q)+2}=
|\operatorname{im}\alpha_E|\,|\operatorname{im}\alpha_{E'}|\)
is recalled in [4, sec. 2].

On \(E\), the classes \(1,-1\) occur. If \(d=\pm2\) occurred,
writing \(X=d(M/N)^2\) with \(M,N\) coprime would imply
\(Z^2=dM^4-3M^2N^2-(4/d)N^4\), with \(Z=YN^3/(dM)\).
The right side is integral, so its rational square root \(Z\)
is integral. Modulo \(8\) the right side is \(5\) when both
\(M,N\) are odd, and \(2\) or \(6\) when exactly one is odd.
None is a square. On \(E'\), the factor
\(X^2+6X+25=(X+3)^2+16\) rules out negative classes.
The point \((5,20)\) realizes the only nontrivial positive class,
\(5\). Both images thus have size two and \(E\) has rank zero.

The model discriminant \(6400\) gives good reduction at \(3,11\).
The point counts are \(4,8\): modulo \(3\) all three abscissas
are roots, and modulo \(11\) the roots \(0,4,10\) give one point
each while \(1,7\) give two each. Both counts include infinity.
Prime-to-characteristic torsion injects under good reduction
[5, prop. VII.3.1]. Modulo \(3\) the prime-to-\(3\)
part of torsion has order dividing \(4\); modulo \(11\) the
\(3\)-primary part is trivial. Hence \(E(\mathbb Q)\) consists of
\(\mathcal O,(-1,0),(0,0),(4,0)\), none with \(-1<X<0\).
This rules out \(x\ne u\). The sum and product of the light
values then recover their unordered pair, as in Proposition A.1.

For the lower bound, \((6,11,1)\) and \((8,3,1)\) both have
first two moments \(72,532\) with weights \(8,2,2\) and have
different heavy values. \(\square\)

Thus four is optimal over the reals and three is optimal over
the rationals and over integer candidates, even positive ones.
For actual marked word counts, Corollary 6.2 is a sufficiency
statement; necessity remains open.

## References

1. C. Dalfó and M. A. Fiol, *A general method to obtain the spectrum and local spectra of a graph from its regular partitions*, *Electronic Journal of Linear Algebra* 36 (2020), 446--460. DOI: [10.13001/ela.2020.5225](https://doi.org/10.13001/ela.2020.5225).
2. C. Dalfó, M. A. Fiol, S. Pavlíková, and J. Širáň, *Spectra and eigenspaces of arbitrary lifts of graphs*, *Journal of Algebraic Combinatorics* 54 (2021), 651--672. DOI: [10.1007/s10801-021-01049-3](https://doi.org/10.1007/s10801-021-01049-3).
3. D. Potts and M. Tasche, *Parameter estimation for nonincreasing exponential sums by Prony-like methods*, *Linear Algebra and its Applications* 439 (2013), 1024--1039. DOI: [10.1016/j.laa.2012.10.036](https://doi.org/10.1016/j.laa.2012.10.036).
4. A. B. Dixit, M. R. Murty, and S. S. Pathak, *A function related to the Mordell--Weil rank of elliptic curves*, *International Journal of Number Theory* 20 (2024), 2267--2275. DOI: [10.1142/S1793042124501094](https://doi.org/10.1142/S1793042124501094).
5. J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009. DOI: [10.1007/978-0-387-09494-6](https://doi.org/10.1007/978-0-387-09494-6).
