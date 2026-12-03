# Exact Geodesic Multiplicities in Finite Heisenberg Groups via Marked Corner Partitions

**WuJun Chen**

Independent Researcher

## Abstract

We give an exact coefficient formula for the number of literal shortest words
representing each element of the finite Heisenberg group of modulus \(m\ge12\)
with the four standard signed generators. Every shortest word belongs to a
unique stratum determined by its actual integer horizontal lift, letter
counts, and integer area. At a fixed stratum there are two cases. If one axis
is monotone, a product of vertical-slot series counts the words. If both
axes have reverse steps, shortestness forces a strict area-defect bound.
Closing with a prescribed ordered suffix then gives a bijection to marked
four-colour corner partitions. An empty-window condition and a terminal
capacity bound give the suffix weight by truncated coefficient extraction.
The stratum bijection and the resulting whole-group count are verified in
Lean 4.

## 1. The counting object

Let \(H_m=(\mathbb Z/m\mathbb Z)^3\) with product
\((x,y,z)(a,b,c)=(x+a,y+b,z+c+xb)\). Use the letters \(E,W,N,S\) for
the unit horizontal steps, with zero third coordinate. A word is a literal
list in this alphabet. Its actual integer evaluation is
\((X(w),Y(w),A(w))\), where \(A=\sum x\,dy\) uses the horizontal
coordinate before each vertical step. Reduction of these three integers
gives its evaluation in \(H_m\).

Write \(\ell_m(g)\) for the minimum length and \(\mathcal W_{\min}(g)\)
for the set of all words of that length representing \(g\). In particular
\(M_m(g)=|\mathcal W_{\min}(g)|\) counts words, not paths modulo rotations,
symmetries, or choice of integer representative. The proof factors the
enumeration by the types of steps actually used, rather than classifying
horizontal fibres one at a time.

**Relation to earlier work.** Blachère gives the standard-generator metric
on the integer Heisenberg group [1]. Alekseev and Magdiev describe its
geodesic language via minimum-perimeter polyominoes, including the
four-corner Young diagram construction and the extension of geodesics to
dead-end words [2, Lemma 1.4, Proposition 1.6 and Theorem 1.7]. The corner
construction also appears in Kurz's enumeration of minimum-perimeter
polyominoes [3]. Vershik and Malyutin study geodesic multiplicity and
restricted partitions for the integer group and its semigroup [4].
Ouvry and Wu enumerate closed walks by length and algebraic area,
including counts refined by horizontal and vertical step totals [5, Appendix A.5];
Ouvry and Polychronakos treat open walks using straight-segment closure
[6]. Here the closing segment is a prescribed **ordered word** and is
part of the counting contract. The contribution is the finite
congruence-quotient assembly: the actual signed lifts and area lifts, the
suffix-filtered corner counts, and the bijections linking them to all
shortest literal words. The corner decomposition and the integer
geodesic language are not new in themselves.

## 2. Four lifts and the distance profile

Use \(a,b\ge0\) for an oriented integer endpoint. Write the four counts as
\((a+u,u,b+v,v)\), put \(i=a+u,\ j=b+v\), and set \(L=a+b+2(u+v)\).
The exact range of integer areas for these counts is

$$
[ab-ij,ij]\cap\mathbb Z. \tag{2.1}
$$

To see this, let \(l,h\) be the minimum and maximum horizontal sites.
Then \(h\le i\), \(h-l\le i\), and
\(A\le (b+v)h-vl=bh+v(h-l)\le ij\). The word
\(S^vE^iN^jW^u\) attains \(ij\). Reversing letter order, without
inverting letters, sends \(A\) to \(ab-A\) by the product law, and attains
the other endpoint. An adjacent transposition of two letters changes area
by a determinant in \(\{-1,0,1\}\). The permutation class is connected
by these transpositions, so every intervening integer occurs. Reflecting
either axis changes the sign of the area; reflecting both preserves it.

**Theorem 1 (actual lifts and fibre profile).** Let \(m\ge12\), and let
\(x_0,y_0\in[0,m-1]\) represent the two horizontal residues.
Every shortest word has actual horizontal coordinates in

$$
\{x_0,x_0-m\}\times\{y_0,y_0-m\}. \tag{2.2}
$$

At any integer budget \(B\), take the area interval for each feasible pair
\((\alpha,\beta)\) in (2.2). To compute it, use
\(a=|\alpha|,\ b=|\beta|\) and \(k=\lfloor(B-a-b)/2\rfloor\);
discard the pair if \(B<a+b\). In (2.1) replace \(ij\) by the maximum
of \((a+u)(b+v)\) over \(u+v=k\), then reflect the interval if exactly
one coordinate is negative. The union of the four modular intervals is
exactly the set of reachable centre residues at that budget.

*Proof.* Put \(d=\min(x_0,m-x_0)+\min(y_0,m-y_0)\),
\(h=\lfloor m/2\rfloor\), and \(K=\lceil 2\sqrt h\rceil\).
The closed case of (2.1), with balanced counts and \(i+j=K\),
realizes every centre residue in at most \(2K\) letters. Thus a
horizontal word of length \(d\) followed by a central correction has
length at most \(d+2K<d+m\): for \(h\ge6\),
\((h-1)^2\ge4h\), so \(K\le h-1\). A lift outside (2.2) has
horizontal Manhattan length at least \(d+m\). This proves the claim
for **every** shortest word. Every reachable point at budget \(B\)
has a shortest representative, so only the same four pairs are
needed for the ball. At a fixed pair the intervals in (2.1) nest as
the product increases. Increasing \(u\) or \(v\) also increases the
product, so the maximum over \(u+v=k\) includes the intervals at all
smaller allocations. Each point of the resulting interval is
attained by (2.1). \(\square\)

There is a useful cardinal form of this profile. For an interval
\([l,h]\) from a signed pair, \(l+h=\alpha\beta\). Class it by the
parity of \((\alpha\beta-x_0y_0)/m\), and let \(C_0(B),C_1(B)\) be
the largest cardinalities in the two classes, each capped at \(m\),
with zero for an empty class. Within each class, translate by a
multiple of \(m\) to equalize endpoint sums and obtain nested intervals.
If neither class saturates and a class interval is nonempty, its
modular complement is the interval \([h+1,l+m-1]\), with endpoint sum
in the opposite parity class. The other class interval is therefore
nested with this complement. Taking the union yields the cumulative
count \(\min(m,C_0(B)+C_1(B))\). Setting \(B=d+r\) gives the exact
cumulative premium profile. The pointwise least feasible budget is
read from **membership** in the interval union, not from its cardinality.

## 3. Shortestness selects the counting rule

**Theorem 2 (geodesic defect dichotomy).** Fix an oriented lift of a
finite geodesic and its counts \((i,u,j,v)\) as above. If \(u=0\)
or \(v=0\), it has a monotone axis. Otherwise define

$$
C=\max(A,ab-A),\qquad \delta=ij-C.
$$

Then \(0\le\delta<\min(i,j)\). The fixed stratum is in bijection with
closed words of counts \((i,i,j,j)\), area \(ij-\delta\), and literal
suffix \(W^aS^b\).

*Proof.* If \(u>0\), removing one east and one west step from the
counts leaves the endpoint fixed. Were \(A\) in the smaller area band
\([ab-(i-1)j,(i-1)j]\), (2.1) would construct a shorter word of the
same integer endpoint and hence the same finite endpoint. Thus
\(C>(i-1)j\). Removing a north/south pair gives \(C>i(j-1)\).
Together with (2.1) this gives the strict defect. This argument
does not use \(m\ge12\).

Keep the oriented word if \(2A\ge ab\) and reverse it otherwise.
This choice depends only on the stratum and produces area \(C\).
The appended west run takes the horizontal coordinate to zero;
the appended south run therefore adds no area. The resulting path
is closed and has exactly the stated counts and suffix. Removing
the suffix restores those open counts and area \(C\); undoing the
fixed reversal recovers the original stratum. The closed word need
not minimize distance to its own central residue. \(\square\)

For \(u=0\), denote the monotone count by \(D(a,j,v;A)\).
At horizontal site \(r\), \(p\) north and \(q\) south steps
contribute area \(r(p-q)\) and have \(\binom{p+q}{p}\) literal
orders. Splitting at the \(a\) east steps gives

$$
D(a,j,v;A)=[U^jV^vT^A]\prod_{r=0}^{a}(1-UT^r-VT^{-r})^{-1}. \tag{3.1}
$$

For \(v=0\) and \(u>0\), exchange the two axes, which maps \(A\)
to \(ab-A\), and use \(D(b,i,u;ab-A)\). If both axes are
monotone, use the first rule only. The same monotone count has a
last-letter recurrence: in a cell with \(e,n,s\) steps of the
three types remaining, removing the last \(E,N,S\) takes the
area to \(A,A-e,A+e\), respectively; omit any term whose last
letter has count zero. The empty word contributes precisely at
zero counts and zero area. This is the recurrence used in Lean.

## 4. Corner parameters are literal

**Theorem 3 (strict-defect corner bijection).** For
\(0\le\delta<\min(i,j)\), canonical cyclic words of counts
\((i,i,j,j)\) and area \(ij-\delta\) are in bijection with four
ordered integer partitions of total size \(\delta\). Here a canonical
word is rooted at the first east step of its cyclic horizontal east run.

*Proof.* Translate horizontal sites into \([0,w]\), where \(w\le i\)
is the span. Since \(A\le jw\) and \(ij-A<j\), the span is exactly
\(i\). From a minimum to a maximum, the displacement \(i\)
uses all \(i\) east steps and no west steps; the complementary
part of the cycle uses all west steps. Thus the horizontal tape
at the canonical cut is \(E^iW^i\). The first east step after
the west run is unique, so this choice is intrinsic, and no
nonidentity cyclic cut fixes the literal word.

Number the vertical slots by \(k=0,\ldots,2i\), with the initial
slot empty and the left boundary at the final slot. Their abscissae
are \(x_k=\min(k,2i-k)\). If \(n_k,s_k\) are the two vertical
counts, the area defect is the nonnegative sum

$$
\delta=\sum_k((i-x_k)n_k+x_ks_k). \tag{4.1}
$$

A wrong sign at a boundary or mixed signs at one slot would cost
at least \(i\). Every interior letter costs at least one, so each
boundary retains a nonempty block of its correct sign. Consequently
a slot does not retain any unrecorded order information.

In the four colours east-north, east-south, west-north, west-south,
a part of size \(r>0\) corresponds to a letter in slot
\(i-r,r,i+r,2i-r\), respectively. Read the part multiplicities
from the interior slots. Conversely, insert the four sets of
multiplicities there and fill the right north block and left
south block to give \(j\) letters of each sign in total.
Every part is less than \(i\); opposite colours in the same
slot would have total weight at least \(i\) and are excluded.
The boundary residuals are nonnegative, in fact positive,
because fewer than \(j\) letters were inserted internally.
These constructions restore the literal slots in both directions.
\(\square\)

## 5. Marked suffix coefficients

Let \(Z_{i,j,\delta}(a,b)\) count **literal closed words** of the
strict-defect stratum that end in \(W^aS^b\). Define

$$
P(T,U)=\prod_{r\ge1}(1-T^r)^{-2}(1-UT^r)^{-2},\qquad P_4(T)=P(T,1).
$$

The variable \(U\) counts parts in the two south colours. It
does not count the remaining south letters at the left boundary.

**Theorem 4 (ordered-suffix coefficient).** For \(1\le a\le i\)
and \(0\le b\le j\), put

$$
Q_x(T,U)=\prod_{r=x+1}^{x+a-1}(1-T^{i-r})(1-UT^r).
$$

Then the exact marked count is

$$
Z_{i,j,\delta}(a,b)=
\sum_{n=0}^{j-b}[T^\delta U^n]P(T,U)Q_0(T,U)
+\sum_{x=1}^{i-a}[T^{\delta-bx}]P_4(T)Q_x(T,1). \tag{5.1}
$$

Negative-degree coefficients are zero. The count is zero if
\(a>i\) or \(b>j\). The remaining rules are

$$
Z_{i,j,\delta}(0,b)=Z_{j,i,\delta}(b,0)\quad(b>0),
\qquad
Z_{i,j,\delta}(0,0)=2(i+j)[T^\delta]P_4(T). \tag{5.2}
$$

*Proof.* A marked occurrence cannot cross the canonical east
root, which is not a letter in the suffix. The last west step
ends at an abscissa \(x\) between \(0\) and \(i-a\).
The \(a-1\) intermediate westward slots must be empty.
At column \(r\) this forbids north offset \(i-r\) and
south offset \(r\), which are precisely the two factors cancelled
by \(Q_x\). At an interior endpoint \(x>0\), the terminal slot
must begin with \(b\) south letters. Slot purity makes this a
lower bound on the west-south multiplicity at offset \(x\).
Deleting exactly \(b\) copies is an invertible shift of defect
by \(bx\) and does not affect any forbidden slot. At \(x=0\),
the terminal block contains \(j-n\) south letters, so the condition
is \(n\le j-b\). For each valid window there is one cut, after
the final west letter if \(b=0\) and after the specified south
prefix otherwise. The canonical word has no nontrivial rotational
period, so these cuts count distinct literal words. Quarter-turn
symmetry maps a west run to a south run, exchanges \(i,j\), and
preserves area on closed words. The empty suffix admits all
\(2(i+j)\) cuts. \(\square\)

Factors of degree greater than \(\delta\) may be discarded.
For a remaining factor of area weight \(r\) and south tag
\(\epsilon\in\{0,1\}\), let \(c(d,h)\) count exact degree \(d\)
with south count at most \(h\). Partition by the multiplicity
at this factor. The zero-copy part reads the old cell. Removing
one copy from the positive part reads the new cell at
\((d-r,h-\epsilon)\), with zero outside the admissible budgets.
This is the truncated recurrence for (5.1), including the
cumulative boundary coefficient. It determines the count without
enumerating the individual corner partition tuples.

## 6. Every shortest word has exactly one stratum

Fix \(g=(x,y,z)\) and \(L=\ell_m(g)\). The index set
\(\mathcal I_m(g)\) consists of a signed pair
\((\alpha,\beta)\) from (2.2), an allocation \(u,v\ge0\)
with \(a+b+2(u+v)=L\), and an integer \(A\) in (2.1).
Here \(a=|\alpha|,\ b=|\beta|\), and the sign-adjusted area must
reduce to \(z\). Let \(\mathcal W_I\) be the oriented literal
words at the specified counts and integer area. The set of indices
is finite; for example \(-L^2\le A\le L^2\).

**Theorem 5 (stratum bijection and exact multiplicity).** For every
\(m\ge12\) and \(g\in H_m\),

$$
\mathcal W_{\min}(g)\ \simeq\
\bigsqcup_{I\in\mathcal I_m(g)}\mathcal W_I,\qquad
M_m(g)=\sum_{I\in\mathcal I_m(g)}
\begin{cases}
D(a,j,v;A),&u=0,\\
D(b,i,u;ab-A),&u>0,\ v=0,\\
Z_{i,j,ij-\max(A,ab-A)}(a,b),&u,v>0 .
\end{cases} \tag{6.1}
$$

*Proof of the bijection.* Decode by restoring the two signs
on an oriented word in \(\mathcal W_I\). The length equation and
the horizontal and central congruences give a word in
\(\mathcal W_{\min}(g)\).

For injectivity, suppose two decoded literal words coincide.
Their actual integer horizontal endpoints agree. The two
choices in each coordinate of (2.2) differ by \(m\), so the
sign choices agree. Applying the same reflections recovers
one and the same oriented word. Its west and south counts
recover \(u,v\), and its integer area recovers \(A\).
Thus both the index and the word in the indexed summand
agree. In particular, equality of residues \(A_1\equiv A_2
\pmod m\) does not identify two integer strata.

For surjectivity, take any shortest word. Theorem 1 gives an
actual pair from (2.2), not just a different word witnessing
a nearby lift. Reflect this word, read its two reverse-step
counts and integer area, and apply (2.1) and the length and
evaluation identities. The resulting index is admissible,
and decoding restores the original word. This exhausts the
literal shortest words. Taking cardinalities and applying
Theorems 2 and 4 and the monotone rule gives the sum. \(\square\)

**Example (two areas in one residue).** For \(m=15\) and
\(g=(0,0,7)\), length \(10\) gives largest absolute area \(6\)
at the zero horizontal lift, whereas length \(12\) gives \(9\).
All nonzero horizontal lifts have length at least \(15\).
Thus the shortest length is \(12\), and both areas \(7\) and \(-8\)
contribute. For \(i+j=6\), write \(i=3+t,\ j=3-t\).
The empty-suffix term uses \([T^{9-t^2-|A|}]P_4(T)\).
The absolute area \(7\) contributes \(12(14+2\cdot4)=264\)
words and absolute area \(8\) contributes \(12(4+2)=72\).
The total is \(336\). Axis and diagonal examples likewise
specialize the same suffix theorem: a unit west run marks
one west step, \(WS\) marks a west-to-south turn, and \(WW\)
tests an empty internal westward slot.

## 7. Formalization and scope

A separate Lean companion proves the actual-lift reduction, the
marked-suffix count, the literal-word stratum bijection, and the
whole-group multiplicity statement under their stated hypotheses.
The monotone count uses a last-letter recurrence in Lean, while the
slot product is proved in the text. Finite computational checks are
consistency tests, not premises of the all-modulus result. The
source-frozen companion and its replay instructions are available
separately from this reading copy.

## References

1. S. Blachère, [Word distance on the discrete Heisenberg group](https://doi.org/10.4064/cm95-1-2), *Colloquium Mathematicum* 95 (2003), 21–36.
2. I. Alekseev and R. Magdiev, [The language of geodesics for the discrete Heisenberg group](https://arxiv.org/abs/1905.03226), 2019.
3. S. Kurz, [Counting polyominoes with minimum perimeter](https://arxiv.org/abs/math/0506428), *Ars Combinatoria* 88 (2008), 161–174.
4. A. M. Vershik and A. V. Malyutin, [Asymptotics of the number of geodesics in the discrete Heisenberg group](https://doi.org/10.1007/s10958-019-04370-2), *Journal of Mathematical Sciences* 240 (2019), 525–534.
5. S. Ouvry and S. Wu, [The algebraic area of closed lattice random walks](https://doi.org/10.1088/1751-8121/ab2107), *Journal of Physics A* 52 (2019), 255201.
6. S. Ouvry and A. Polychronakos, [Algebraic area enumeration for open lattice walks](https://doi.org/10.1088/1751-8121/aca573), *Journal of Physics A* 55 (2022), 485005.
