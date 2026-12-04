# What Can a Composable Fusion Summary Forget?

**WuJun Chen**

Independent Researcher | December 4, 2026

**Paper XLVIII | Version 1.0**

*RIME Paper XLVIII, version 1.0. Complete-log composition, minimal summaries,
and sharp distinguishing depth for circular coalescence.*

## Abstract

Two words are executed independently on a labelled circular
singleton seed. We seek composable summaries that recover the complete
ordered effective fusion log of concatenation. For every $n\ge3$, a
representation minimizing the number of attained values retains the
complete log and forgets exactly rank-one terminal phase. Suffixes
distinguish every higher-rank labelled placement. Filtered preimages compute
the product without replay, and left prefixes never shorten a least
separating context. At rank two, a shortest directed fusion word determines
the placement among configurations with no earlier fusion. This gives exact
pairwise separation; restriction to two representative atoms yields the
sharp all-rank depth $\lfloor 5n/3\rfloor-2$. The rank classification and
the joint enumeration of Paper XLV give the exact minimum class count:

$$
C_n=n!+\sum_{s=2}^{n}\frac{n!}{s!}\,s\binom ns.
$$

**Keywords:** circular coalescence; fusion log; monoid congruence;
composable summary; distinguishing word; history expansion

## 1. The Composition Contract

Take $n\ge3$ labelled sites modulo $n$, initially occupied by their
respective singleton packets. The raw letters are $p:i\mapsto i+1$ and
$d:1\mapsto0$, with $d$ fixing all other sites. A $d$ with both ports occupied
records the two nonempty parent packets in port order $(0,1)$ and merges
them. All other steps are silent. The observer $O$ reads the whole ordered
effective log, including the entries produced before a new context is run.

A composable representation assigns a value $h(w)$ to each raw word,
satisfies $h(uv)=h(u)h(v)$, and recovers the complete log from $h(w)$.
The same representation is used for both independently generated fragments.
We seek the smallest possible number of attained values of $h$.

Paper XLIII \cite{chenFuture2026} studies the future output of
selected registration and absorption events; its full-summary comparison
also concerns that registered history. Paper XLIV \cite{chenPrefix2026}
adds a prefix of the selected absorption records to the predictive
observer. Here there is no selected source set or registration rule: every
effective fusion is observed, and the same summary type must support both
inputs of chronological composition.

The two-sided observation contract uses the classical syntactic-congruence
idea: identify words that no left and right context can distinguish
\cite{pinSyntactic1997}. Here the observation is an ordered log rather than
language membership. The results below give its exact quotient and sharp
distinguishing depth for the specified circular action.

## 2. The Product of Independent Summaries

Write $j(w)=(M_w,L_w)$, where $M_w$ sends each source atom to its current
site and $L_w$ is the log. Let $J_n$ be the set of these generated pairs.
Given a map $M$, define $\Phi_M(K)$ by replacing both parents of each
entry of $K$ by their preimages under $M$. Delete an entry if either
preimage is empty; otherwise retain its parent order and its place in the
filtered list.

**Proposition 2.1 (filtered composition).** The product on generated pairs is

$$
(M,L)\star(N,K)=(N\circ M,\ L\mathbin{+\!\!+}\Phi_M(K)).
$$

It is associative and satisfies $j(uv)=j(u)\star j(v)$.

**Proof.** After each prefix of the second word with independent map $Q$,
its packet at site $i$ is $Q^{-1}(\{i\})$, whereas in the concatenation the
packet is $M^{-1}(Q^{-1}(\{i\}))$. Thus an independent merge becomes an
actual merge precisely when both parents survive pullback. An independent
silent step cannot become a merge, and union commutes with pullback. The
initial log $L$ remains in front. Hence $j(uv)=j(u)\star j(v)$, and
associativity on generated pairs follows from word concatenation.
$\square$

## 3. Exact Minimality and Prefix Elimination

**Theorem 3.1 (prefix elimination).** For any generated summaries $x,y$
and length budget $b\ge0$, the following are equivalent:

1. Some context $u,v$ of total raw length at most $b$ distinguishes
   $x,y$ by their complete logs.
2. Some right suffix $v$ of raw length at most $b$ distinguishes them.

In particular $d_{\mathrm{two\text{-}sided}}(x,y)=d_{\mathrm{right}}(x,y)$ for every
separable pair. The remaining pairs have no separator in either contract.

**Proof.** A fixed prefix $j(u)=(P,H)$ induces a function on the log read:
$O(j(u)\star z)=H\mathbin{+\!\!+}\Phi_P(O(z))$. Thus if the same prefix
produces different logs from $x\star j(v)$ and $y\star j(v)$, their logs
were already different. The suffix alone costs $|v|\le b$. The converse
uses the empty prefix.
$\square$

**Theorem 3.2 (the minimum composable quotient).** For $x=(M,L)$ and
$y=(N,K)$, equality of logs in every two-sided context holds exactly when

$$
L=K\quad\text{and}\quad
\bigl[M=N\ \text{or}\ \operatorname{rank}M=\operatorname{rank}N=1\bigr].
$$

This relation, denoted $\equiv_{\log}$, is a monoid congruence. Its quotient
attains the minimum number of values for the composition contract.

**Proof.** By Theorem 3.1 it suffices to classify right contexts. Different
logs are distinguished by the empty word. With the same log the ranks
agree, since each effective event reduces rank by one. Equal joint states
are indistinguishable. At rank one no suffix can emit another effective
fusion, so the terminal phase is immaterial.

For rank $s\ge2$, the chronological suffix
$W_q=p^{[2-q]_n}(dp)^{n-2}$, with brackets denoting the least nonnegative
residue, sends the chosen site $q$ to port $0$ and every other site to
port $1$. Indeed the initial rotation sends $q$ to site $2$. Each
$dp$ sends $0,1$ to $1$ and advances the remaining sites; site $2$
reaches $0$ only on the last block. The number of new log entries is
$s-1-\mathbf1_{\{q\text{ occupied}\}}$. If occupation differs at $q$,
this distinguishes the logs. If the occupied sets agree, choose an
occupied site $q$ with different packets. Appending one $d$ reads that
packet as the left parent of the final event. The length of $W_qd$
is at most $3n-4$.

Two-sided indistinguishability is stable under multiplication on either
side. Moreover, if $h(w)=h(w')$ for any correct composable representation,
associativity and observation recovery give equal logs in every context.
Choosing one realizing word per quotient class therefore requires at least
one distinct representation value per class. The quotient product and log
read attain this lower bound.
$\square$

### Multiplication of Minimal Summaries

Represent the class of a generated pair by one of two tagged values:

$$
\widehat j(w)=
\begin{cases}
\operatorname{Placed}(M_w,L_w),&\operatorname{rank}M_w\ge2,\\
\operatorname{Terminal}(L_w),&\operatorname{rank}M_w=1.
\end{cases}
$$

The log read simply returns the stored list in either case. Write $\Vert$
for list concatenation. The product below takes only the two stored values.

| Left summary | Right summary | Product |
| --- | --- | --- |
| $\operatorname{Placed}(M,L)$ | $\operatorname{Placed}(N,K)$ | Compute $P=N\circ M$ and $H=L\Vert\Phi_M(K)$. Return $\operatorname{Placed}(P,H)$ if $P$ has rank at least two, and $\operatorname{Terminal}(H)$ otherwise. |
| $\operatorname{Placed}(M,L)$ | $\operatorname{Terminal}(K)$ | Return $\operatorname{Terminal}(L\Vert\Phi_M(K))$. |
| $\operatorname{Terminal}(L)$ | Any summary | Return $\operatorname{Terminal}(L)$. |

In the second row the omitted right map is constant, so the composite is
constant regardless of its phase; the new log uses only $M,L,K$. In the
last row the omitted left map is constant, so at most one of the two
disjoint parents in any right record has a nonempty preimage. No new log
entry survives, and the composite remains rank one. Thus every terminal
summary $z$ is a left zero element of the quotient: $z\star x=z$
for every $x$. The three rows are the original product followed by the
class projection, so they compute $\widehat j(uv)$ from $\widehat j(u)$ and
$\widehat j(v)$ without choosing a terminal phase or replaying either word.

## 4. Exact Distinguishing Depth

**Lemma 4.1 (first fusion of two packets).** Let distinct nonempty packets
$A,B$ occupy sites $a,b$. Put $r_a=[1-a]_n$, $r_b=[1-b]_n$, and
$k=[a-b]_n\in\{1,\ldots,n-1\}$. The directed cost is the least word length
whose first effective fusion has the specified ordered record $(B,A)$.
It is $r_a+2k-1$, attained by $w_{a\to b}=p^{r_a}(dp)^{k-1}d$.
The least time to the first fusion in either direction is

$$
\tau(a,b)=\min\{r_a+2k-1,\ r_b+2(n-k)-1\}.
$$

**Proof.** Before fusion, track the potential $r_a+2k-1$ at the current
sites. A rotation keeps $k$ fixed and decreases $r_a$ by at most one.
A nonfusing $d$ moving $A$ changes $r_a$ from zero to one and decreases
$k$ by one, giving a net drop of one. A nonfusing $d$ moving $B$ increases
$k$ by one and leaves $r_a$ unchanged; an inactive $d$ changes neither.
Thus each letter before fusion decreases the potential by at most one.
The predecessor for $(B,A)$ has $(a,b)=(1,0)$ and potential one, so the
initial potential bounds the prefix length plus the final $d$.
The proposed word attains the bound: its rotation places $A$ at $1$ and
$B$ at $1-k$; each of the next $k-1$ blocks returns $A$ to $1$ and advances
$B$ one site towards $0$. The last $d$ fuses them. Interchanging $A,B$
gives the other orientation.
$\square$

**Lemma 4.2 (directed rigidity).** Let $x=(a,b)$ and $y=(c,d)$ place
the same two named packets, with each placement using two distinct
sites. If $\tau(y)\ge |w_{a\to b}|$
and $w_{a\to b}$ emits $(B,A)$ from $y$ as it does from $x$, then $y=x$.

**Proof.** Write $r=r_a$ and $k=[a-b]_n$. The hypothesis on $\tau(y)$
forces the matching record to occur on the last letter. Just before it,
$B$ must be at $0$ and $A$ at $1$. The point map of $(dp)^{k-1}$ has
port-$0$ preimage $\{1-k\}$
and port-$1$ preimage $\{1,0,\ldots,2-k\}$, read modulo $n$. This follows by
adding one site at a time to the port-$1$ preimage; at each block $0$ goes
to $1$, $1$ stays there, and other sites advance. Thus after $p^r$ the
two placements have the same site for $B$, and the competing $A$ is at $1-h$ for
some $0\le h\le k-1$. If $h=0$ the placements coincide. Otherwise its
initial gap is $k-h$, and its first-fusion time is at most
$[r+h]_n+2(k-h)-1\le r+2k-1-h<|w_{a\to b}|$.
This contradicts the hypothesis on $\tau(y)$.
$\square$

**Corollary 4.3 (exact pairwise separation).** For two different
two-packet placements $x,y$ of the same named packets, observed from
empty logs, the least length of a separating suffix is

$$
\delta(x,y)=\min\{\tau(x),\tau(y)\}.
$$

**Proof.** Below the minimum, both logs remain empty. Take an optimal
directed fusion word for a placement attaining the minimum, choosing its
direction by Lemma 4.1. The other placement cannot fuse earlier and, by
Lemma 4.2, cannot emit the same record at the last letter. The word
therefore separates the pair, including when the two first-fusion costs tie.
$\square$

**Theorem 4.4 (exact all-rank depth).** For $n\ge3$ and either context
contract, every inequivalent pair of generated summaries admits a
separating context within budget $B$ if and only if $B\ge D_n$, where

$$
D_n=\max_{a\ne b}\tau(a,b)=n-2+\left\lfloor\frac{2n}{3}\right\rfloor
   =\left\lfloor\frac{5n}{3}\right\rfloor-2.
$$

**Proof.** By Theorem 3.1 it suffices to consider suffixes. Different
current logs need no additional letters. For the remaining inequivalent
pairs, the maps differ and their common rank is at least two. A complete
log determines the source-atom partition: start from the singletons and
perform its recorded unions; silent steps do not change packet membership.
Thus the two summaries have the same packets. Choose an atom whose site
differs and a second atom in a different packet. These atoms remain in
distinct packets on both sides. Restrict each newly emitted ordered parent record
to those two atoms, discarding an entry if a restricted parent is empty.
This gives exactly the two-atom execution log: $p$ rotates the restriction,
and $d$ emits an event there precisely when both restricted ports are
occupied. The two restricted placements differ, so Corollary 4.3 gives a
separator. The full logs have a common old part, so any difference
in these filtered suffix logs implies a difference in the complete logs.
Its length is at most $\max\tau$.

For attainment, start with the actual word $W_0$ of Section 3. Its two
packets are at $0$ and $1$. To place them at distinct sites $a,b$, first
hold the second packet at $1$ and move the first backwards from $0$ to
$a-(b-1)$, which is not $1$. The sites on this route are
$0,n-1,\ldots,2$; no move crosses the occupied site $1$. A move from
$j+1$ to the empty site $j$ is the raw word $p^{[-j]_n}dp^{[j]_n}$. A final
rotation by $[b-1]_n$ aligns the two packets. The whole suffix is
fusion-free, so both assignments $(a,b)$ and $(b,a)$ are reachable with
the same complete log of $W_0$. They are inequivalent by Theorem 3.2.
With only these two packets present,
no shorter word than $\tau(a,b)$ can emit a full event in either
assignment. A maximizing pair of sites therefore gives the actual
lower-bound witness.

Finally, relabel so that $r_a<r_b$ and put $h=r_b-r_a$, so $k=h$.
Then $\tau=r_a+\min(2h,2n-h)-1$. For fixed $h$ the largest allowed
$r_a$ is $n-1-h$, and hence
$D_n=n-2+\max_{1\le h<n}\min(h,2n-2h)$. The minimum inside the maximum
is at most $2n/3$ and is an integer; at $h=\lfloor2n/3\rfloor$ it
equals $h$. This gives the stated closed form.
$\square$

## 5. Three Complexity Scales

The enumeration and routing comparison use results of
Paper XLV v1.0 \cite{chenFusion2026},
*History-Preserving Quadratic Normal Forms for Circular Coalescence*:

- **Same-order routing (Proposition 3.3, used in Section 6).** Two placements of the same named
  packets in the same cyclic order are connected by a fusion-free raw word.
  In rank one a rotation suffices. Appending such a word to a realized
  history changes its placement but preserves its entire log.
- **Rank-refined joint count (Theorem 5.2).** From a fixed rank-$t$ start,
  there are $t!/s!$ actual complete logs ending at rank $s$, and each has
  $s\binom ns$ attainable literal endpoints, for $1\le s\le t$. We use
  $t=n$ with the labelled singleton start.

Paper XLV supplies the unquotiented joint count; Theorem 3.2 determines which
identifications can be made. At rank one, $n!$ logs each have $n$ phases.
The minimum number of composable values is therefore

$$
C_n=|J_n|-(n-1)n!
   =n!+\sum_{s=2}^{n}\frac{n!}{s!}\,s\binom ns.
$$

For $n=3,4,5$, the minimum composable monoid has respectively
$27,220,2025$ elements, with sharp distinguishing depths $3,4,6$.

**Growth.** We have $\log C_n=\log(n!)+2\sqrt n+O(\log n)$. For the upper
bound, use $\binom ns\le n^s/s!$ and $s\le n$. The sum of squares of
$(\sqrt n)^s/s!$ is bounded by the square of their sum, $e^{2\sqrt n}$,
so $C_n/n!\le 1+n e^{2\sqrt n}$. For the lower bound take
$s=\lfloor\sqrt n\rfloor$ for sufficiently large $n$. Then
$\binom ns=(n^s/s!)\prod_{i=0}^{s-1}(1-i/n)$ and the log of this product
is $O(1)$, since $\sum_{i<s}i/n=O(1)$. The log of the selected summand in
$C_n/n!$ is $s\log n-2\log(s!)+O(\log n)=2\sqrt n+O(\log n)$ by Stirling's
formula.

The **shortest realization length** measures a word *from the seed* to a
specified target. Let $R_n^{\rm joint}$ and $R_n^{\rm quotient}$ be the
worst shortest lengths over joint states in $J_n$ and over their classes
in $J_n/{\equiv_{\log}}$, respectively. Paper XLV, Corollary 4.2 and
Theorem 6.4, gives the uniform
upper bound $7n(n-1)/2$ for joint realizations and the exact length
$3n(n-1)/2-1$ of a specified all-right target. Projecting to the minimal
class cannot increase the minimum. Conversely, one final rotation restores
any lost rank-one phase in at most $n-1$ letters, without altering the log.
Consequently

$$
R_n^{\rm quotient}\le R_n^{\rm joint}
\le R_n^{\rm quotient}+n-1,
$$

and both worst realization lengths are $\Theta(n^2)$.

| Quantity | What is measured | Exact value or scale |
| --- | --- | --- |
| $C_n$ | Number of values of a minimum composable representation | $n!+\sum_{s=2}^{n}(n!/s!)s\binom ns=n!\exp(2\sqrt n+O(\log n))$ |
| $R_n^{\rm joint}$ | Worst shortest word from the seed to a joint log--endpoint target | $\Theta(n^2)$ |
| $R_n^{\rm quotient}$ | Worst shortest word from the seed to a complete-log quotient class | $\Theta(n^2)$; within $n-1$ of $R_n^{\rm joint}$ |
| $D_n$ | Worst shortest additional context separating two given summaries | $\lfloor5n/3\rfloor-2$ |

## 6. Relation to the Right History Expansion

Let $S_n$ be the monoid of transformations generated by $p,d$. In its right
Cayley graph, a transition edge is an edge whose target cannot reach its
source. The right Karnofsky--Rhodes construction retains the final
transformation and the set of transition edges traversed by a word
\cite[Section 2.4]{rhodesSchilling2019}. Here paths start at the actual
identity of $S_n$; write $\operatorname{KR}^{\mathrm{act}}_n$ for this
root convention. The convention in \cite{rhodesSchilling2019} adjoins a
separate identity even to a monoid. Identifying that extra root with the
actual identity gives a surjection onto $\operatorname{KR}^{\mathrm{act}}_n$.

The transition edges in the actual-root graph are exactly the effective
fusions. A fusion lowers rank, which cannot increase on any subsequent
path. Rotations are reversible. A nonfusing $d$ fixes the placement or
moves one packet into a hole; same-order routing (Paper XLV,
Proposition 3.3) gives a fusion-free return path. Since each transition
spends one rank, decreasing source rank recovers its chronological order.
Replacing an edge $M\xrightarrow{d}N$ by the ordered parents
$(M^{-1}(\{0\}),M^{-1}(\{1\}))$ therefore gives surjective monoid maps

$$
\operatorname{KR}^{\mathrm{act}}_n
\twoheadrightarrow J_n
\twoheadrightarrow J_n/{\equiv_{\log}}.
$$

Both maps send the class of a word to its summary; their compatibility
with multiplication follows from concatenation and Proposition 2.1.

At $n=3$ the first projection is an isomorphism with the actual identity as
root. A rank-three event names its two parents at ports $0,1$, and the
remaining packet is forced at the only other site. A rank-two event
names every packet. In either case the parent record recovers the whole
predecessor transformation, and $d$ gives the target of the edge. At
$n\ge4$, use a common rank-three log with two chosen cyclic neighbors
at ports $0,1$, and put the third packet at site $2$ or site $3$. The
two placements are reachable with the same log by same-order routing.
After $d$ both records are equal, and same-order routing gives a common
rank-two endpoint. The rank-three transition edges differ, so the
projection is strict.

The next projection $J_n\to J_n/{\equiv_{\log}}$ is strict for every
$n\ge3$, since each of the $n!$ rank-one logs has $n$ distinct phases.
Before projection these form a rectangular band with
$(c_i,L)\star(c_j,K)=(c_j,L)$, where $c_i$ is the constant map to $i$.
After projection the log coordinate alone forms a left-zero semigroup,
with each element absorbing every right input even in the whole quotient.

The second map is not a Rees quotient: it retains the $n!$ distinct
terminal logs. The two projections discard transition-placement data and
terminal phase, respectively, while preserving every ordered fusion record.

## 7. Computational Artifacts

The accompanying source package, `experiments/paper48/` in the
[RIME Lite repository](https://github.com/dooven-prime/rime-lite/tree/paper48-v1.0/experiments/paper48), contains
the Lean formalization, theorem-to-source correspondence and finite
controls, with fixed dependency revisions and reproduction instructions.
The formalization covers filtered composition, contextual minimality,
the exact class count and sharp distinguishing depth. The growth estimate,
realization-cost comparison and history-expansion comparison are proved
in the text.

Raw refinement of all reachable joint summaries gives depths
$3,4,6,8,9$ for $n=3,\ldots,7$. An independently implemented two-packet
automaton checks the first-fusion distances and worst depth through
$n=30$, and the exact pairwise formula for all $24{,}309$ unordered pairs
across $n=3,\ldots,12$. These are finite consistency checks; the
all-parameter conclusions follow from the proofs above.

## 8. Conclusion

Chronological composition with complete-log observation determines a
precise limit on forgetting: only the terminal phase of a rank-one
summary may be discarded. The resulting minimal monoid has
$n!\exp(2\sqrt n+O(\log n))$ values, while its worst realization cost is
quadratic and its sharp distinguishing depth is $\lfloor5n/3\rfloor-2$.
The filtered product and two-packet reduction separate these three scales
within the same fixed transformation system.
