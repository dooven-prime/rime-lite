# Representation-Theoretic Companion to Fusion-Log Enumeration

**WuJun Chen**

Independent Researcher

## Abstract

We decompose two towers of prefix observations of complete ordered
circular fusion logs. For observations that retain a literal terminal
placement, the source relabelling and site rotation group acts freely
after the first recorded fusion. Every history increment after the first
is therefore a sum of regular modules. A fixed-point calculation gives
the endpoint Fourier multiplicities as Ramanujan sums and determines
the first increment by subtraction. The log-only tower carries a
symmetric-group action instead, with multiplicities given by skew
tableaux. At rank one a literal endpoint still retains the physical phase.

**Keywords:** circular coalescence; fusion logs; permutation modules;
prefix observations; Ramanujan sums

## 1. Actual Objects and the Rotation Action

In the circular model of Paper XLV v2.0 [1], the letter \(\mathtt p\)
rotates all sites by one, and \(\mathtt d\) sends site \(1\) to site \(0\)
by packet union. A complete log records each effective fusion in
chronological order, including the ordered parents at sites \(0,1\).
A literal endpoint specifies the packet at each physical site.

Fix a legal positively ordered literal start \(P_0\) with \(t\) nonempty,
disjoint named packets on \(n\) sites, where
\[
 n\ge3,\qquad 1\le s\le t\le n,\qquad d=t-s.
\]
Let \(\mathcal L=\mathcal L(P_0,d)\) be its actual complete ordered fusion
logs, \(\mathcal J=\mathcal J(P_0,d)\) its jointly attainable pairs
\((H,P)\) of such a log and an exact literal endpoint, and
\(\mathcal B=\mathrm{Endpoints}(P_0,s)\) the endpoint image. Execution
words witness membership without adding elements to these sets.
The boundary-deletion equivalence [1, Lemma 5.1] identifies
\[
 \mathcal L\simeq X_{t,d},\qquad
 X_{t,d}=\{(b_1,\ldots,b_d): b_i\in\mathbb Z/t, b_i\ne b_k\ (i\ne k)\}.
 \tag{1}
\]
Each entry is an original boundary deleted by an ordered fusion record.
The bijection distinguishes the two parent orders when only two packets
remain. Joint realization [1, Theorem 4.1] makes each such log attainable
with any compatible endpoint. The endpoint counts and fibres used below
are those of [1, Theorem 5.2 and Proposition 5.3].

The geometric group used throughout the actual-joint tower is
\[
 G=C_t\times C_n,\qquad
 (r,k)(H,P)=(T_rH,R_kT_rP).
 \tag{2}
\]
Here \(T_r\) cyclically relabels initial packet tokens and their unions;
\(R_k\) rotates terminal physical sites. With unequal initial packet
sizes, \(T_r\) need not be induced by an atom permutation. Relabelling
preserves ordered adjacency of the schedule, and the rotated endpoint
is compatible with that relabelled schedule. Thus [1, Theorem 4.1] makes
(2) an action on actual data from the fixed start.

On \(\mathbb C[\mathcal J]\), use its orthonormal basis of actual pairs.
For \(0\le j\le d\), let
\[
 \mathcal O_j=\{(P,H_{\le j}):(H,P)\in\mathcal J\},\qquad b_j=|\mathcal O_j|,
\]
and let \(Q_j\) average over each observation fibre. Set
\(\Delta_0=Q_0\) and \(\Delta_j=Q_j-Q_{j-1}\) for \(j\ge1\).

**Theorem 1 (regular history increments).** These operators give an
orthogonal decomposition into \(G\)-submodules,
\[
 \mathbb C[\mathcal J]
   =\bigoplus_{j=0}^{d}\operatorname{im}\Delta_j.
 \tag{3}
\]
For every existing positive depth define \(m_j=b_j/(tn)\). These are
nonnegative integers and
\[
 \begin{aligned}
 \operatorname{im}\Delta_0&\cong\mathbb C[\mathcal B],\\
 \operatorname{im}\Delta_1\oplus\mathbb C[\mathcal B]
   &\cong\mathbb C[G]^{\oplus m_1} &&(d\ge1),\\
 \operatorname{im}\Delta_j
   &\cong\mathbb C[G]^{\oplus(m_j-m_{j-1})} &&(2\le j\le d).
 \end{aligned}
 \tag{4}
\]
The observation maps determine the increment subspaces, but do not select
a canonical basis or splitting into individual regular copies.

The first history layer complements the endpoint base in a sum of
regular modules. Later increments are themselves sums of regular
modules. Sections 3--5 give the proof and the exact multiplicities.

## 2. Two Forgetting Representations

The log-to-survivor map and the actual joint-to-endpoint map have different
domains, actions and kernels. Let \(Y_{t,s}\) be the set of \(s\)-subsets
of \(\mathbb Z/t\). Write
\[
 \begin{aligned}
 \sigma:X_{t,d}&\longrightarrow Y_{t,s},&
 \sigma(b_1,\ldots,b_d)&=(\mathbb Z/t)\setminus\{b_1,\ldots,b_d\},\\
 f_{\rm phys}:\mathcal J&\longrightarrow\mathcal B,&
 f_{\rm phys}(H,P)&=P.
 \end{aligned}
 \tag{5}
\]
The first map is equivariant for abstract \(S_t\) boundary relabelling;
the second is equivariant for (2). For either map \(f\), linearize by
\(F(e_x)=e_{f(x)}\). A normalized section is
\[
 J_f(e_y)=\frac1{|f^{-1}(y)|}\sum_{x\in f^{-1}(y)}e_x.
 \tag{6}
\]
Surjectivity gives \(FJ_f=I\), and equivariance follows because the action
bijects fibres. Hence \(\mathbb C[\mathrm{domain}]=\operatorname{im}J_f
\oplus\ker F\). The kernel is spanned by differences of basis elements in
the same fibre. In particular
\[
 \begin{aligned}
 \chi_{\ker F}&=\chi_{\mathbb C[X_{t,d}]}-\chi_{\mathbb C[Y_{t,s}]},\\
 \chi_{\ker F_{\rm phys}}
   &=\chi_{\mathbb C[\mathcal J]}-\chi_{\mathbb C[\mathcal B]}.
 \end{aligned}
 \tag{7}
\]
Pull back the abstract character along \(G\to C_t\subset S_t\).
For \(t=n=4,s=2\), the source-only half-turn
\((2,0)\) gives abstract kernel character \(-2\) but physical kernel
character \(0\). The simultaneous half-turn \((2,2)\) gives physical
kernel character \(-8\).

Every survivor fibre in (5) has \(d!\) elements. The literal-endpoint
fibres [1, Proposition 5.3] instead have sizes
\[
 |f_{\rm phys}^{-1}(P)|=
 \begin{cases}d!,&s\ge2,\\t!,&s=1.\end{cases}
 \tag{8}
\]
At rank one the literal placement shows the full packet and its site,
but not the surviving original boundary. The abstract map remembers that
boundary, and a second map \(Y_{t,1}\to\{*\}\) forgets it.

The abstract modules are
\[
 \mathbb C[X_{t,d}]\cong\operatorname{Ind}_{S_s}^{S_t}\mathbf1,
 \qquad
 \mathbb C[Y_{t,s}]\cong
   \operatorname{Ind}_{S_s\times S_d}^{S_t}\mathbf1.
 \tag{9}
\]
These identifications follow from the stabilizers of a tuple and a subset.
They describe a transported boundary-label action; a general element of
\(S_t\) is not being asserted to preserve the physical circular geometry.

## 3. The Prefix Towers and Orthogonal Increments

For a finite set \(\Omega\) with nested observation fibres \(B_j(x)\),
define
\[
 A_je_x=\frac1{|B_j(x)|}\sum_{y\in B_j(x)}e_y.
\]
The matrix is self-adjoint. Averaging twice leaves it unchanged, and
refinement gives
\[
 A_jA_k=A_{\min(j,k)}.
 \tag{10}
\]
Indeed averaging a finer-fibre average over a coarse fibre gives its original
coarse average: each finer denominator cancels the number of entries in that
fibre. Conversely a coarse-constant vector is already finer-constant. No
uniform fibre-size assumption is needed. If the last observation is injective,
\(A_d=I\). Expanding products of successive differences now proves
orthogonality and the resolution of identity (3). A group preserving the
observations commutes with all these operators. Normalized fibre-sum bases
identify \(\operatorname{im}A_j\) with the observation permutation module.

The first tower lives on \(\mathbb C[X_{t,d}]\) and remembers only the
first \(j\) deleted boundaries, equivalently the first \(j\) complete
records. Write its projections as \(A_j^{\rm log}\), and increments as
\(E_0=A_0^{\rm log}\), \(E_j=A_j^{\rm log}-A_{j-1}^{\rm log}\). Then
\[
 \begin{aligned}
 \dim\operatorname{im}E_0&=1,\\
 \dim\operatorname{im}E_j
   &=\frac{t!}{(t-j)!}-\frac{t!}{(t-j+1)!},&&1\le j\le d.
 \end{aligned}
 \tag{11}
\]
For a partition \(\lambda\vdash t\), let \(f^{\lambda/(q)}\) count
standard skew tableaux after removing a one-row diagram of length \(q\),
with value zero if that diagram is not contained in \(\lambda\). Then
\[
 \begin{aligned}
 [\operatorname{im}E_0:S^\lambda]&=[\lambda=(t)],\\
 [\operatorname{im}E_j:S^\lambda]
   &=f^{\lambda/(t-j)}-f^{\lambda/(t-j+1)},&&1\le j\le d.
 \end{aligned}
 \tag{12}
\]
To see this, the prefix stabilizer is \(S_{t-j}\), so
\(\operatorname{im}A_j^{\rm log}\cong
\operatorname{Ind}_{S_{t-j}}^{S_t}\mathbf1\).
The symmetric-group branching rule [2] and Frobenius reciprocity give
one multiplicity for each restriction path ending at the one-row shape.
Those paths are counted by the skew tableaux. Orthogonal subtraction
gives the nonnegative differences in (12).

The second tower is the actual endpoint-retaining tower of Section 1. The
joint count and the completion fibres (8) give
\[
 b_j=
 \begin{cases}
 \displaystyle\frac{t!}{s!(d-j)!}\,s\binom ns,&s\ge2,\\[2mm]
 \displaystyle n\frac{t!}{(t-j)!},&s=1,
 \end{cases}
 \qquad0\le j\le d.
 \tag{13}
\]
At visible rank \(s\ge2\), the endpoint exposes the survivor set; a
length-\(j\) prefix leaves \((d-j)!\) orders of its complement. At rank
one the survivor is invisible and the completion count is \((t-j)!\).
Every listed prefix extends to an admissible complete log, and
[1, Theorem 4.1] realizes it with the compatible endpoint. Thus (13)
counts actual observations.

Consequently \(\dim\operatorname{im}\Delta_0=b_0\) and
\(\dim\operatorname{im}\Delta_j=b_j-b_{j-1}\). Moreover
\[
 \ker F_{\rm phys}
   =\bigoplus_{j=1}^{d}\operatorname{im}\Delta_j,
 \tag{14}
\]
because \(Q_0=J_{f_{\rm phys}}F_{\rm phys}\).

## 4. Endpoint Characters and Fourier Multiplicities

For representatives \(0\le r<t\), \(0\le k<n\), the actual endpoint
character is
\[
 \chi_0(r,k)=
 \begin{cases}
 s\binom{t/\ell}{s/\ell}\binom{n/\ell}{s/\ell},
   &s\ge2,\quad r/t=k/n,\quad\ell=t/\gcd(t,r)\mid s,\\
 0,&s\ge2\text{ and otherwise},\\
 n[k=0],&s=1.
 \end{cases}
 \tag{15}
\]
At the identity \(\ell=1\). For \(s\ge2\), an endpoint consists of a
survivor set, an occupied-site set and one of their \(s\) positive cyclic
matchings. A fixed endpoint requires invariant sets with the same cyclic
index shift. On survivors the shift is \(sr/t\), and on sites it is
\(sk/n\). Both shifts are in \([0,s)\), so equality modulo \(s\) forces
the synchronized fraction in (15). Both sets are
unions of length-\(\ell\) rotation orbits, giving the two binomial choices.
Every cyclic matching is then fixed. At rank one only a site rotation can
move the full packet, proving the last case.

Define
\[
 \psi_{a,b}(r,k)=
   \exp\!\left(2\pi i\left(\frac{ar}{t}+\frac{bk}{n}\right)\right),
 \qquad(a,b)\in\mathbb Z/t\times\mathbb Z/n.
\]
Character inner products applied to (15) give the base multiplicities
\[
 \mu^{(0)}_{a,b}=\frac{s}{tn}
   \sum_{\ell\mid\gcd(t,n,s)}
     \binom{t/\ell}{s/\ell}\binom{n/\ell}{s/\ell}\,c_\ell(a+b)
 \quad(s\ge2),
 \tag{16}
\]
and
\[
 \mu^{(0)}_{a,b}=[a=0]\quad(s=1).
 \tag{17}
\]
Here
\(c_\ell(q)=\sum_{0\le u<\ell,\ \gcd(u,\ell)=1}e^{2\pi iqu/\ell}\)
is the Ramanujan sum. To derive (16), parametrize the nonzero character
terms by \((r,k)=(tu/\ell,nu/\ell)\) with \(\ell\mid\gcd(t,n,s)\)
and \(u\) coprime to \(\ell\). The conjugate Fourier factor sums to
\(c_\ell(-(a+b))=c_\ell(a+b)\). The plus sign reflects the synchronized
positive rotations in (2). At rank one the sum over \(r\) instead selects
\(a=0\), leaving every site frequency once. Integrality and nonnegativity
also follow from these being multiplicities of an actual permutation module.

## 5. Regular Layers and the Joint Grading

At every positive depth \(j\), the \(G\) action on \(\mathcal O_j\)
is free. A fixed first complete record determines its first deleted original
boundary, so source rotation must have \(r=0\). A fixed nonempty named
literal endpoint then requires \(k=0\): a site rotation cannot leave the
position of a specified nonempty packet fixed otherwise. This argument
retains the ordered binding when only two packets remain.

Each free orbit is a copy of \(G\). Thus \(m_j=b_j/(tn)\) is an integer
and \(\operatorname{im}Q_j\cong\mathbb C[G]^{\oplus m_j}\) for every
existing positive depth. Orthogonal subtraction gives
\[
 \begin{aligned}
 [\operatorname{im}\Delta_0:\psi_{a,b}]&=\mu^{(0)}_{a,b},\\
 [\operatorname{im}\Delta_1:\psi_{a,b}]&=m_1-\mu^{(0)}_{a,b},\quad d\ge1,\\
 [\operatorname{im}\Delta_j:\psi_{a,b}]&=m_j-m_{j-1},\quad2\le j\le d.
 \end{aligned}
 \tag{18}
\]
The finite abelian group has precisely the \(tn\) characters \(\psi_{a,b}\).
Its commuting finite-order unitary operators are simultaneously diagonalizable,
and each character occurs once in the regular module. Equality of all their
multiplicities therefore proves the \(G\)-module isomorphisms (4).

For an explicit joint grading, write \(\rho\) for (2) on
\(\mathbb C[\mathcal J]\) and put
\[
 \Pi_{a,b}=\frac1{tn}\sum_{(r,k)\in G}
    \overline{\psi_{a,b}(r,k)}\rho(r,k),\qquad
 \mathcal V_{j,a,b}=\operatorname{im}(\Delta_j\Pi_{a,b}).
\]
Root-of-unity orthogonality makes the \(\Pi_{a,b}\) mutually orthogonal
spectral projections summing to identity. Equivariance makes them commute
with every \(\Delta_j\). Their products give the orthogonal decomposition
\[
 \mathbb C[\mathcal J]
   =\bigoplus_{j=0}^{d}\bigoplus_{a,b}\mathcal V_{j,a,b}.
 \tag{19}
\]
The dimension of each summand is given by (18).

All boundary cases are included:

- If \(d=0\), only the endpoint base exists and the physical forgetting
  kernel is zero. No positive-depth \(m_j\) is introduced.
- If \(s\ge2,d\ge1\), then \(b_d=b_{d-1}\) and \(\Delta_d=0\).
  The endpoint and first \(d-1\) records determine the last event. For
  \(d=1\) the vanishing layer is the first; it is not an application of
  the depth-two statement to an undefined \(m_0\).
- At rank one, \(m_j=(t-1)!/(t-j)!\). The first increment has multiplicity
  \([a\ne0]\), independent of \(b\). For \(t\ge3\), the last layer
  is regular with multiplicity \((t-1)!/2\); at \(t=2\) it is instead
  the first layer. At \(t=1\) no positive-depth layer exists.

For example, \(t=n=4,s=2\) has base multiplicities 5 at even \(a+b\)
and 4 at odd \(a+b\); \(m_1=m_2=9\). Its increment dimensions are
\(72,72,0\). At \(t=n=4,s=1\), instead, \(m_1,m_2,m_3=1,3,6\), so
the second and third layers are respectively two and three copies of
\(\mathbb C[C_4\times C_4]\). Its increment dimensions are \(4,12,32,48\).

## 6. Cost and Behavioral Observations

The rotation action is on joint objects, not their shortest realization
lengths. For the singleton start, Paper XLV v2.0 [1, Theorem 8.1] gives
a unique cost maximizer in each rank. A nontrivial site rotation fixes
the log but changes the position of every named packet, so it sends that
maximizer to a strictly cheaper joint object of the same rank. In
particular, the maximal-cost stratum is not \(G\)-invariant.

The minimum log quotient used in [1, Corollary 10.2] forgets the terminal
site at rank one. The endpoint-retaining tower here keeps that site,
giving the rank-one base one copy of each site frequency in (17).

Paper XLIV [3] instead retains registration origin, prefixes of selected
absorptions, and future per-letter event behavior. Selecting events from
a complete log need not commute with truncation at the same depth. The
linear forgetting kernels here do not test the report, guard, and
transition conditions of a behavioral right congruence [4].

## References

1. W. Chen, *History-Preserving Quadratic Normal Forms for Circular Coalescence: Exact Rank Radii and Near-Extremal Rigidity*, RIME Paper XLV, version 2.0 (2026). [10.5281/zenodo.25091749](https://doi.org/10.5281/zenodo.25091749).
2. B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric Functions*, 2nd ed., Graduate Texts in Mathematics 203, Springer (2001). [10.1007/978-1-4757-6804-6](https://doi.org/10.1007/978-1-4757-6804-6).
3. W. Chen, *Prefix Memory and the Growth Spectrum of Event Observers*, RIME Paper XLIV, version 1.0 (2026). [10.5281/zenodo.24156272](https://doi.org/10.5281/zenodo.24156272).
4. W. Chen, *Checking Consumer-Relative State Sufficiency: Exact Quotients and History Counterexamples for Event-Anchored Executions*, RIME Paper XL, version 1.0 (2026). [10.5281/zenodo.23494084](https://doi.org/10.5281/zenodo.23494084).
