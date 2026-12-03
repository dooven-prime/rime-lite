# Kernel Systoles, Spectral Moments, and Lift Costs in Marked Cayley Quotients

**WuJun Chen**

Independent Researcher

## Abstract

Let \(q:G\to H\) be a surjection of finite groups, with both word metrics
defined by the same marked alphabet. The least length \(\sigma_q\) of a
nonidentity kernel element has two exact interpretations. It is the first
positive order at which the new and quotient spectral blocks have different
normalized moments. It also determines the least second-lift premium on
each quotient distance layer \(r\le\lfloor\sigma_q/2\rfloor\): the value is
\(\sigma_q-2r\), and an attaining fibre is obtained by cutting a shortest
kernel word. At a specified shortest lift, a comparison of two labelled
matrix coefficients detects the second-lift cost exactly. The global and
local comparisons both reduce to counts of actual words whose endpoints
were identified by the quotient. We also give an even-return certificate
for the ambient kernel radius and apply the metric and spectral bounds
to reduction between prime-power unit groups under Dirichlet GRH.

**Keywords:** Cayley quotient; word metric; spectral moment; graph cover;
kernel systole; lift cost

## 1. Introduction

A quotient can forget information that is cheap to recover in one fibre
and expensive to recover in another. The first question here is not the
diameter of the source group, but when the quotient first identifies two
endpoints that can be reached at small cost. The second is what spectral
data can detect about that identification.

We compare two different spectral observations. The first retains only
the normalized trace of each block at each order. Its first distinguishing
order is the least length of a nonidentity kernel word. The second compares
entries at a *specified* lift. Its first positive order is the least cost
of a different lift in that fibre. This comparison retains the endpoint
label, whereas the trace averages over endpoints. The global observation
gives the exact lower envelope of the local onset costs on the near
distance layers.

The methods are word lifting, a shortest-word cut, and the orthogonal
splitting attached to a regular partition. Equitable partition
intertwining and walk aggregation are classical [1, Lemmas 2.1--2.2];
voltage covers provide the representation-theoretic context
for the trace splitting [2, Sec. 4]. Short relations and local
isomorphism in Cayley quotients are closely related [3, Lemma 5.6].
In the covering-spectrum setting, the shortest closed
geodesic with a nonclosed lift already gives a relative covering scale
[4, Corollary 4.5]. Here the spectral comparison is
between the adjacency blocks of a specified finite marked quotient.
The purpose is to give the metric envelope and the exact
trace and coefficient comparisons together, using one marked cost
contract.

The use of a declared operator block is related to the sectorized
operator language of [5], but here the quotient determines the
averaging projection. The premium relative to the least cost in an
observation fibre is analogous to the cost comparison in [6].
Here the observations are group endpoints and their images, and the
actions are invertible group translations. Neither a history replay
theorem nor a sectorization axiom from those works is used.

## 2. Marked Words and Blocks

Let \(q:G\twoheadrightarrow H\) be a surjective homomorphism of finite
groups. Put \(K=\ker q\), \(k=|K|>1\), \(N=|G|\), and \(M=|H|\), so
\(N=kM\). Let \(\mathcal A\) be a finite nonempty alphabet of size \(d\),
with a valuation \(a\mapsto s_a\in G\) whose values generate \(G\).
An inverse permutation of the marks takes each \(s_a\) to \(s_a^{-1}\).
Words act by right multiplication in their written order. The alphabet
in \(H\) is the same \(\mathcal A\), evaluated by \(q(s_a)\). Distinct
marks with equal values, including quotient loops, remain distinct.

Write \(\ell_G,\ell_H\) for the shortest word lengths from the identity,
and \(c_L^G(x,z)\), \(c_L^H(y,v)\) for the numbers of marked words of
length exactly \(L\) taking one indicated vertex to the other. Abbreviate
\(c_L^G(z)=c_L^G(1,z)\) and similarly on \(H\). For a fixed start, every
quotient word has exactly one marked lift. In particular

$$
c_L^H(q(x),y)=\sum_{q(z)=y}c_L^G(x,z).
\tag{2.1}
$$

Let \(A,B\) be the integer adjacency matrices, counting one step per
mark, and \(P_G=A/d,\ P_H=B/d\). Powers of \(A,B\) count walks and hence
literal words. For the incidence matrix \(J(x,y)=\mathbf1_{q(x)=y}\),
one has \(AJ=JB\) and \(J^\top J=kI\). Thus \(J/\sqrt{k}\) embeds the
quotient space isometrically into the source space for counting inner
products. Its image consists of functions constant on each fibre, and the
orthogonal projection to this image is

$$
\Pi=k^{-1}JJ^\top.
$$

The mark permutation makes \(P_G\) and \(P_H\) symmetric. The restriction
of \(P_G\) to \(\operatorname{im}\Pi\) is equivalent to \(P_H\), and the
orthogonal complement is invariant. Denote the latter restriction by
\(P_{\mathrm{new}}\), of dimension \(N-M\). Define the full-space masked
power

$$
C_L=P_G^L(I-\Pi).
$$

For \(L>0\) its trace is the trace of \(P_{\mathrm{new}}^L\); at zero order
the mask is \(C_0=I-\Pi\), not the identity on the full space. From
\(P_G^LJ=JP_H^L\) we have for every \(L\ge0\)

$$
C_L(x,z)=P_G^L(x,z)-k^{-1}P_H^L(q(x),q(z)).
\tag{2.2}
$$

## 3. The Kernel Systole and Sharp Distance Layers

The quotient cannot increase length, and lifting a shortest quotient
word from the identity proves

$$
\ell_H(y)=\min_{q(u)=y}\ell_G(u).
$$

Call an attaining \(u\) a shortest lift. The premium of \(g\) is
\(\Delta_q(g)=\ell_G(g)-\ell_H(q(g))\). Define the ambient systole and radius
of the kernel by

$$
\sigma_q=\min_{h\in K\setminus\{1\}}\ell_G(h),\qquad
R_q=\max_{h\in K}\ell_G(h).
$$

If \(u\) is a shortest lift of \(q(g)\), then \(u^{-1}g\in K\) and the
triangle inequality gives \(\Delta_q(g)\le R_q\). A longest kernel element
attains equality. Thus \(R_q\) is the maximum premium, whereas \(\sigma_q\)
measures the first collision.

**Proposition 3.1 (Vertex-ball injectivity).** The restriction of \(q\)
to \(\{g:\ell_G(g)\le r\}\) is injective exactly when \(2r<\sigma_q\).
The largest integer radius with this property is
\(\lfloor(\sigma_q-1)/2\rfloor\).

**Proof.** A collision \(q(u)=q(v)\) between distinct points of that
ball gives \(u^{-1}v\in K\setminus\{1\}\) with length at most \(2r\).
Conversely, if \(\sigma_q\le2r\), split a shortest word for an attaining
kernel element into pieces \(a,b\) of lengths at most \(r\). The values of
the inverse of \(a\) and of \(b\) lie in the ball, are distinct, and have
the same image. This is a statement about vertex sets, not about induced
marked subgraphs. \(\square\)

For any shortest lift \(u\) of \(y\) define

$$
\gamma_q(y)=\min_{\substack{q(g)=y\\g\ne u}}\Delta_q(g).
$$

The comparison set is nonempty since \(k>1\). If the shortest lift is not
unique then every choice of \(u\) leaves a shortest lift in the comparison
set, so \(\gamma_q(y)=0\); otherwise the choice is unique.

**Theorem 3.2 (Sharp near-distance layers).** For every \(y\in H\),
\(\gamma_q(y)\ge\max\{0,\sigma_q-2\ell_H(y)\}\). For each integer \(r\)
with \(0\le 2r\le\sigma_q\) the distance layer is nonempty and

$$
\min_{\ell_H(y)=r}\gamma_q(y)=\sigma_q-2r.
\tag{3.1}
$$

**Proof.** If \(u\) is a shortest lift and \(g\ne u\) is another lift,
then \(\sigma_q\le\ell_G(u^{-1}g)\le\ell_H(y)+\ell_G(g)\), giving the
lower bound. For sharpness, take a word of length \(\sigma_q\) for a
nonidentity kernel element and cut it after \(r\) marks. Write \(a,b\)
for the two pieces and \(u=\operatorname{val}(a)^{-1}\),
\(v=\operatorname{val}(b)\). They have a common image \(y\), and they
are distinct since \(u^{-1}v\ne1\). Each piece is shortest for its value:
otherwise replacing it would shorten the original word. Consequently
\(\ell_G(u)=r\) and \(\ell_G(v)=\sigma_q-r\).

If a lift \(z\) of \(y\) were shorter than \(r\), then \(z\ne u\) and
\(\ell_G(u^{-1}z)<2r\le\sigma_q\), a contradiction. Hence
\(\ell_H(y)=r\), and \(v\) supplies a second premium of
\(\sigma_q-2r\). The universal lower bound proves (3.1). \(\square\)

At the last layer, an even systole \(2r\) produces a fibre with two
shortest lifts. For an odd systole \(2r+1\), the witness fibre has a
unique shortest lift and second premium one. More generally, when
\(2\ell_H(y)+s<\sigma_q\), exactly one lift of \(y\) has premium at most
\(s\).

For a binary linear code \(K\le \mathbb F_2^n\) with the coordinate
marks, \(\sigma_q\) is the minimum distance and a shortest lift is a
minimum-weight representative of a syndrome. The unique-lift bound is
then the usual half-distance principle of error correction
[7, Sec. 5].

## 4. What the Two Observations Detect

For \(L>0\) write
\(\mu_{\rm old}(L)=M^{-1}\operatorname{tr}(P_H^L)\) and
\(\mu_{\rm new}(L)=(N-M)^{-1}\operatorname{tr}(P_{\mathrm{new}}^L)\).
The second denominator is the dimension of the new space, not the rank
of its walk operator.

**Theorem 4.1 (First global distinction).** For every positive integer
\(L\),

$$
\mu_{\rm old}(L)-\mu_{\rm new}(L)
=\frac{k}{(k-1)d^L}\sum_{h\in K\setminus\{1\}}c_L^G(h).
\tag{4.1}
$$

The difference is nonnegative, for odd as well as even orders, and it is
positive exactly when a word of length \(L\) reaches a nonidentity kernel
element. Its first positive order is \(\sigma_q\).

**Proof.** Left translation makes the return count constant across
starting vertices. Thus the old trace is \(M c_L^H(1)/d^L\), and the new
trace is \((N c_L^G(1)-M c_L^H(1))/d^L\), by the orthogonal splitting.
Substituting \(N=kM\) and then using (2.1) at the identity gives (4.1).
The sign and the first positive order follow from the literal count
interpretation. \(\square\)

**Theorem 4.2 (First local distinction).** Fix a lift \(u\) of \(y\) and
define the comparison

$$
D_L(y,u)=P_H^L(1,y)-\frac{k}{k-1}C_L(1,u),\qquad L\ge0.
$$

Then

$$
D_L(y,u)=\frac{k}{(k-1)d^L}
       \sum_{\substack{q(g)=y\\g\ne u}}c_L^G(g).
\tag{4.2}
$$

If \(u\) is shortest, the first positive order is
\(\tau_q(y)=\ell_H(y)+\gamma_q(y)\). For \(u=1\) and \(L>0\) the
comparison equals the difference in (4.1).

**Proof.** Substitution of (2.2) gives
\(D_L(y,u)=\frac{k}{k-1}(P_H^L(1,y)-P_G^L(1,u))\). Apply (2.1)
and the normalization \(d^{-L}\) to obtain (4.2), including at zero.
The set of lengths with positive comparison is exactly the set of
lengths of words reaching a lift other than \(u\). Its least element is
the minimum cost among those lifts. This argument requires no monotonicity
of the support with respect to \(L\). At the identity, (4.2) gives (4.1)
directly. \(\square\)

**Corollary 4.3 (The global order determines the local lower envelope).**
Let \(L_*\) be the first positive order at which the normalized moments
differ. Then for every \(0\le r\le\lfloor L_*/2\rfloor\),

$$
\min_{\ell_H(y)=r}\tau_q(y)=L_*-r .
\tag{4.3}
$$

This follows by substituting \(L_*=\sigma_q\) in (3.1) and adding \(r\).
It gives a minimum over a layer, not the local onset at a prescribed
point. To recover the entire fibre cost histogram one can instead keep
the entries \(P_G^L(1,g)\) for each lift \(g\): the first positive entry
for that endpoint occurs at \(\ell_G(g)\), from which its premium follows.

**Example 4.4.** For \(\mathbb Z/(2m)\to\mathbb Z/m\), \(m\ge2\), with
marks \(+1,-1\), the nonidentity kernel element is \(m\), so
\(\sigma_q=R_q=m\). A quotient point of distance \(r\) has lifts of
lengths \(r\) and \(m-r\). Thus every point in each near layer attains
(3.1). Below order \(m\) the two normalized moments agree; at order
\(m\) the all-positive and all-negative words are the two additional
quotient returns. The kernel has size two for every \(m\).

**Example 4.5.** Reduce units modulo \(16\) to units modulo \(8\) with
prime-and-inverse marks for \(3,5,7\). The nonidentity kernel unit \(9\)
has length two, witnessed by \(3^2\), and no one-mark word reaches it.
The quotient points \(3,5,7\) all have length one. Over \(3\), both \(3\)
and \(11=3^{-1}\) are one-mark lifts; over \(5\) the corresponding
lifts are \(5\) and \(13=5^{-1}\). The two marks \(7,7^{-1}\) instead
give a single lift, since \(7^{-1}=7\) modulo \(16\). The other lift is
\(15=3\cdot5\), of length two. Thus the three second premiums are
\(0,0,1\) at the same distance. The layer minimum is zero, but the local
comparison detects the different onset at \(7\).

## 5. An Even-Return Certificate

The first strict moment difference and the saturation of a whole fibre
are distinct. There is an integer test for the latter. Set

$$
U_s=JB^sJ^\top,\qquad E_s=kA^s-U_s,\qquad
\delta_s=kc_{2s}^G(1)-c_{2s}^H(1).
$$

Using \(A^sJ=JB^s\), symmetry and \(J^\top J=kI\), one has
\(A^sU_s=U_sA^s=U_{2s}\) and \(U_s^2=kU_{2s}\). Therefore

$$
E_sE_s^\top=kE_{2s}.
$$

The squared norm of each row of \(E_s\) equals \(k\delta_s\), by the
identity and left translation. Cauchy--Schwarz now bounds the absolute
inner product of any two rows by \(k\delta_s\), with equality on the
diagonal. Equivalently,

$$
\max_{x,z}\big|k c_{2s}^G(x,z)-c_{2s}^H(q(x),q(z))\big|=\delta_s.
\tag{5.1}
$$

If \(c_{2s}^H(y)>\delta_s\), then every lift of \(y\) has an actual word
of length \(2s\). In particular \(k c_{2s}^G(1)<2 c_{2s}^H(1)\) implies
\(R_q\le2s\). This sufficient test cannot pass when \(2s<\sigma_q\):
then \(c_{2s}^G(1)=c_{2s}^H(1)\) and \(k\ge2\).

Suppose that the absolute eigenvalues of \(P_{\mathrm{new}}\) are
bounded by \(\rho\). For \(s>0\),
\(\operatorname{tr}(P_{\mathrm{new}}^{2s})=M\delta_s/d^{2s}\) and this
trace is at most \((N-M)\rho^{2s}\). Also
\(P_H^{2s}(1,1)=\sum_y P_H^s(1,y)^2\ge1/M\), by symmetry,
Cauchy--Schwarz and the unit row sum. Thus

$$
(N-M)\rho^{2s}<1\quad\Longrightarrow\quad R_q\le2s .
\tag{5.2}
$$

The quotient return lower bound does not require an estimate of the
quotient spectral gap.

## 6. Arithmetic Reduction

Let \(D\mid Q\), \(D\ge2\), and reduce units modulo \(Q\) to units modulo
\(D\). Mark primes \(p\le X\), \(p\nmid Q\), and their inverses, retaining
exactly these marks at the lower modulus. A word of length \(L\) gives
a positive numerator \(a\) and denominator \(b\), both at most \(X^L\),
by multiplying its positive and negative prime marks separately. If
the word gives a nonidentity kernel element, then \(D\mid(a-b)\) and
\(a\ne b\). Thus \(D+1\le\max(a,b)\le X^L\). This argument is a relative
version of the height obstruction used for short prime relations in
[8, Sec. 2]. It holds without an estimate of the
character sums. In particular, \(X^L\le D\) ensures matching return
counts at length \(L\), and \(X^{2\ell_H(y)+s}\le D\) ensures exactly
one lift with premium at most \(s\) when the word metric is defined.

For the asymptotic comparison take \(X=(\log Q)^B\), with \(B>2\) fixed.
The rational-field case of [8, Theorem 1.1]
gives, under Dirichlet GRH, degree asymptotic to \(2\operatorname{Li}(X)\)
and nontrivial eigenvalues (inverse-paired character sums)
\(O(\sqrt X\log(QX))\). In particular the source is generated for
sufficiently large \(Q\). The new modes, being a subset of the nontrivial
modes, satisfy \(\rho\ll_B(\log Q)^{1-B/2}\log\log Q\).
For any fixed \(0<\eta<B/2-1\), this is eventually at most
\((\log Q)^{-\eta}\). An even length at least
\(\log(2Q)/(\eta\log\log Q)\) then satisfies (5.2), since \(N\le Q\).

If \(D\ge Q^\delta\) for fixed \(\delta>0\) and the kernel is nontrivial,
the height inequality gives the matching lower order. Hence both
\(\sigma_q\) and \(R_q\) have order \(\log Q/\log\log Q\) with constants
depending on \(B,\delta\). In particular, for fixed \(p\) along
\(Q=p^j\to D=p^{j-1}\), the kernel has size \(p\). For any sequence of
quotient points of length \(o(\log Q/\log\log Q)\), the shortest lift
is eventually unique, and every other lift has premium of order
\(\log Q/\log\log Q\), by the lower bound of Theorem 3.2 and the upper
bound \(R_q\).

## 7. Conclusion

The kernel systole is a relative invariant of a marked quotient. It is
at once the first nontrivial kernel word length, the first normalized
moment distinction, and the parameter of the sharp near-layer envelope.
The labelled comparison distinguishes the least cost of an alternative
lift in a specified fibre, rather than only the first collision anywhere.

The finite identities, metric witnesses and integer height inequality
have companion Lean proofs. The arithmetic asymptotics use the stated
external GRH estimate; the finite formalization does not include that
input or the limiting argument.

## References

1. C. Dalfó and M. A. Fiol, *A general method to obtain the spectrum and local spectra of a graph from its regular partitions*, *Electronic Journal of Linear Algebra* 36 (2020), 446--460. DOI: [10.13001/ela.2020.5225](https://doi.org/10.13001/ela.2020.5225).
2. C. Dalfó, M. A. Fiol, S. Pavlíková, and J. Širáň, *Spectra and eigenspaces of arbitrary lifts of graphs*, *Journal of Algebraic Combinatorics* 54 (2021), 651--672. DOI: [10.1007/s10801-021-01049-3](https://doi.org/10.1007/s10801-021-01049-3).
3. P. Easo and T. Hutchcroft, *Uniform finite presentation for groups of polynomial growth*, *Discrete Analysis* (2025), 1--29. DOI: [10.19086/da.127778](https://doi.org/10.19086/da.127778).
4. B. de Smit, R. Gornet, and C. J. Sutton, *Sunada's method and the covering spectrum*, *Journal of Differential Geometry* 86 (2010), 501--537. [arXiv:0905.0380](https://arxiv.org/abs/0905.0380).
5. W. Chen, *Sectorized Observable Framework: A Typed Static Object Language with Exact Marked Finite Realizations*, RIME Paper VIII (2026). DOI: [10.5281/zenodo.21977464](https://doi.org/10.5281/zenodo.21977464).
6. W. Chen, *Fusion Elimination and Exact History-Cost Extrema on Stacked Rings*, RIME Paper XLVII, version 1.1 (2026). DOI: [10.5281/zenodo.24667245](https://doi.org/10.5281/zenodo.24667245).
7. R. W. Hamming, *Error detecting and error correcting codes*, *Bell System Technical Journal* 29 (1950), 147--160. DOI: [10.1002/j.1538-7305.1950.tb00463.x](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x).
8. D. Jao, S. D. Miller, and R. Venkatesan, *Expander graphs based on GRH with an application to elliptic curve cryptography*, *Journal of Number Theory* 129 (2009), 1491--1504. DOI: [10.1016/j.jnt.2008.11.006](https://doi.org/10.1016/j.jnt.2008.11.006).
