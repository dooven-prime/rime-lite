# Entry Sections and Relation-Valued Descent

### In Single-Defect Circular Automata

**WuJun Chen**

Independent Researcher

*RIME Paper XXVII, version 2.0. Intrinsic entry selection, exact shortest-exit fibers, and source-addressed completion relations for circular automata.*

***

## Abstract

Among the 1,800 collision-rooted defects at $n=6$, exactly 1,704 are synchronizing. An intrinsic entry section gives Type-I descent for 1,700 and Type-II-only descent for four. For every $n\ge7$, we construct a mass endpoint whose shortest-exit fiber has two words, except at $n=8$, where it has three. The words fuse distinct source-addressed packet pairs, so the fused pair cannot be recovered from the mass endpoint alone. On a separate 35-context carrier at $n=7$, a finite completion relation yields Low Transport and closure within 27 units of maturity credit. An atom-addressed handoff realizes the return on those contexts in the typed setting of Paper XXVIII.

**Keywords:** synchronizing automata; circular automata; entry section; shortest exits; source-addressed packets; relation-valued descent.

## Notation Table

| Symbol | Meaning |
|---|---|
| $Q=\mathbb Z/n\mathbb Z$ | finite state set in the declared circular scope |
| $p$ | fixed cyclic permutation letter $p(i)=i+1\pmod n$ |
| $d$ | collision-rooted rank-$(n-1)$ defect letter |
| $d_n$ | canonical all-$n\ge 7$ defect $(0,1,\dots,n-4,n-2,n-3,0)$ |
| $\mu_t=t_*\mathbf 1$ | image-fiber mass of a transformation $t$ |
| $\mu_0^{(n)},\mu_t^{(n)}$ | two-$p^2d$ rank-$(n-3)$ carrier state and rank-$(n-4)$ exit endpoint |
| $\Pi_n(w,c)$ | source-addressed packet fiber $\{s\in Q:(w_{\mathrm{carr}}w)(s)=c\}$ |
| $L_n,\Phi_n$ | lifted token step and exact $d$-invariant potential on $\mathbb N$ |
| $M(\mu)$, $\tau(\mu)$ | collision mass and maturity potential |
| $S(\mu\to\mu')$ | endpoint-normalized corridor surplus |
| $P_{\le3}$ | exact nonrecursive terminal base $P_1\cup P_2\cup P_3$ |
| $C_r=(A,d,\mu_r,\chi_r)$ | typed source-rank-$r$ context |
| $\Sigma_r^{(n)}$ | future-free selector from source rank $r$ in ambient size $n$ |
| $\mathcal E_6^{\rm entry},\pi_6,\widetilde\sigma_6$ | admissible-entry relation, its action projection, and the chosen right inverse |
| $\operatorname{Im}^{\rm idx}(\Sigma)$ | selector image retaining its source index |
| $\mathcal R_4^{(7)}(X)$ | complete source-addressed completion relation at checkpoint $X$ |
| $\mathcal E(Y)$ | admitted endpoint-shortest heavy-pair exit words from $Y$ |
| $\Gamma(Y,t)$ | passive image of $\mathcal E(Y)$ under $t$ |

## 1. Introduction

Let $p$ be a cycle and $d$ a rank-$(n-1)$ defect letter with one binary
kernel. A reset word can be split into corridors, each ending at a strict
fusion. Recording only the mass at each site is sufficient for the rank and
length accounting of a corridor, but it does not identify the packets that
were transported and fused.

This distinction leads to two separate questions: which reachable states
can serve as descent checkpoints, and what information must a completion
receipt retain? At $n=6$, even a reachable rank-four state with legitimate
ancestry need not admit local descent. Section 3 instead chooses an entry
from each synchronizing rooted action using only its defect. For every
$n\ge7$, Section 4 exhibits tied shortest exits to the same mass endpoint
with different fused packets, and counts all exits in that fiber.

Sections 5--8 use a relation of source-addressed completions to prove
descent on a particular 35-context carrier at $n=7$. Each context needs
one legal descending completion. Figure 1 compares the two fixed-size
constructions.
Section 9.3 compares this finite construction with the typed return
interface of Paper XXVIII [@paper28].

![Entry selection from a rooted defect and completion from a typed
checkpoint. The two panels describe separate fixed-size
constructions.](../../figures/paper27/fig1_entry_relation_interface_v2.pdf)

## 2. Mass, Corridors, and Two-Corridor Accounting

Words act from left to right. Thus, for a mass state $\mu$ and a letter $a$,

$$
 \mu_{ta}=a_*\mu_t.
$$

For a transformation $t:Q\to Q$, define its image-fiber mass by

$$
 \mu_t(y)=|t^{-1}(y)|.
$$

Its rank and collision mass are

$$
 r(\mu)=|\operatorname{supp}(\mu)|,
 \qquad
 M(\mu)=\sum_y\binom{\mu(y)}2.
$$

For a nonuniform mass state of rank `r`, define the maturity potential

$$
 \tau(\mu)=\|\mu\|_2^2+(r-1)(n-r)-2n+1,
$$

with the separate convention $\tau(\mathbf1)=0$ at the uniform initial mass.

A strict-exit word preserves rank until its final fusion. Its surplus is
$S(\mu\to\mu')=\tau(\mu')-\tau(\mu)-\ell$, where $\ell$ is its length.
For a nonuniform source of rank $r$ and a target of rank $r-q$, this becomes

$$
 S(\mu\to\mu')=2\Delta M+q(2r-q-n-1)-\ell,
 \qquad \Delta M=M(\mu')-M(\mu).
 \tag{2.1}
$$

At the uniform start use $\tau(\mathbf1)=0$ in the defining difference.
In particular, the one-letter entry $d$ has surplus zero. Along a reset
route the surpluses telescope:

$$
 \sum S=(n-1)^2-\text{total word length}.
 \tag{2.2}
$$

The two-corridor rule allows two types.

- **Type I:** one strict exit with $S\ge0$.
- **Type II:** an endpoint-shortest strict exit with $S_1<0$, followed by a
  strict exit with $S_1+S_2\ge0$.

Endpoint-shortest means shortest among strict exits from the given source
to the specified mass endpoint. All tied words are retained when their
packet transports are used. When only Type-I existence is at issue,
minimizing length at its endpoint cannot decrease the surplus.

For the given action, $P_1$ consists of rank-one masses. A rank-two mass
belongs to $P_2$ if it admits a Type-I exit to $P_1$. A rank-three mass
belongs to $P_3$ if it admits a Type-I exit to $P_1\cup P_2$ or a Type-II
block of ranks $3\to2\to1$. The terminal base is

$$
 P_{\le3}=P_1\cup P_2\cup P_3.
$$

## 3. Fixed n=6: An Intrinsic Entry Section

Let

$$
 Q=\mathbb Z/6\mathbb Z,
 \qquad p(i)=i+1.
$$

Let $d$ be a collision-rooted rank-five defect with binary kernel $K_d$ and
collision image $0$. Let $m$ be the unique coordinate omitted from
$\operatorname{im}(d)$. The kernel-image mass $\mu_d=d_*\mathbf1$ has mass two
at $0$, mass zero at $m$, and mass one elsewhere.

Define

$$
 a(d)=\min\{a\in\{0,1,2\}:p^a(m)\notin K_d\}.
 \tag{3.1}
$$

The minimum exists because $m,p(m),p^2(m)$ are distinct while $K_d$ has two
points.

### Lemma 3.1 (short-entry normal form)

Among all strict exits from $\mu_d$ to rank four, irrespective of their
mass endpoints, the shortest word is

$$
 p^{a(d)}d,
 \qquad a(d)\in\{0,1,2\}.
$$

**Proof.** If the current rank-five support is $Q\setminus\{x\}$ with
$x\in K_d$, then a non-strict application of $d$ satisfies

$$
 d(Q\setminus\{x\})=\operatorname{im}(d)=Q\setminus\{m\}.
 \tag{3.2}
$$

Thus every non-strict $d$ resets the support to $Q\setminus\{m\}$. In a
strict exit

$$
 p^{a_0}d\,p^{a_1}d\cdots p^{a_k}d,
$$

removing the initial non-strict segments leaves the final segment strict.
This deletion preserves the rank drop but need not preserve the mass
endpoint. A shortest strict exit with no endpoint prescribed therefore has
one copy of $d$, and (3.1) gives its least rotation exponent. $\square$

The short entry is activated and Type I: at rank five its length is at
most three, and (2.1) gives a maturity increment of at least four.

### Definition 3.2 (predecessor idempotent)

Set

$$
 \operatorname{PredIdem}(d)
 \iff d^2=d
 \quad\text{and}\quad
 K_d=\{0,p^{-1}(0)\}.
$$

Define the intrinsic section

$$
 \sigma_6(d)=
 \begin{cases}
 p^5d,&\operatorname{PredIdem}(d),\\
 p^{a(d)}d,&\text{otherwise}.
 \end{cases}
 \tag{3.3}
$$

The exceptional clause recognizes predecessor-collapse geometry; it does not
recognize an action string or query future escape.

### Proposition 3.3 (rooted scope classification)

The 1,800 collision-rooted binary rank-five defects split exactly into

$$
 24\ \mathcal A\text{-preserving}
 \;\sqcup\;
 72\ \mathcal E\text{-preserving}
 \;\sqcup\;
 1\ \operatorname{PredIdem}
 \;\sqcup\;
 1703\ \text{generic defects},
 \tag{3.4}
$$

where

$$
 \mathcal A=\{\{0,3\},\{1,4\},\{2,5\}\},
 \qquad
 \mathcal E=\{\{0,2,4\},\{1,3,5\}\}.
$$

The first two classes preserve a nontrivial quotient and are not
synchronizing. In this exact fixed scope, the remaining 1,704 defects are
synchronizing. The converse direction in this sentence is a finite
classification, not an all-`n` block-system theorem.

Let $\mathcal S_6$ denote these 1,704 synchronizing rooted defects. Counts for
the section are taken in its indexed graph

$$
 \operatorname{Im}^{\rm idx}(\sigma_6)
 =\{(d,\operatorname{end}(\sigma_6(d))):d\in\mathcal S_6\}.
$$

Thus the action index is retained even when two actions have the same mass
endpoint. The ordinary endpoint projection of this graph is not what is
counted below.

To make the word *section* literal, define the admissible-entry relation

$$
 \mathcal E_6^{\rm entry}
 =\{(d,w):d\in\mathcal S_6,\;
     w\text{ is an admissible activated }5\to4\text{ entry for }d\},
 \qquad
 \pi_6(d,w)=d.
 \tag{3.4a}
$$

The selected lift

$$
 \widetilde\sigma_6(d)=(d,\sigma_6(d)),
 \qquad
 \pi_6\circ\widetilde\sigma_6
 =\operatorname{id}_{\mathcal S_6}
 \tag{3.4b}
$$

is therefore a choice section of $\pi_6$. It is unrelated to the
`Option`-valued signature sections of Paper XXIV [@paper24].

### Lemma 3.4 (predecessor zero-surplus comb at n=6)

For the predecessor idempotent, repeated use of $p^5d$ produces

$$
 (2,1,1,1,1,0)
 \xrightarrow{p^5d}(3,1,1,1,0,0)
 \xrightarrow{p^5d}(4,1,1,0,0,0)
 \xrightarrow{p^5d}(5,1,0,0,0,0)
 \xrightarrow{p^5d}(6,0,0,0,0,0),
$$

with zero surplus in every block. The shortest strict entry $p^2d$ is
activated but is not selected:

$$
 (d,\operatorname{end}(p^2d))
 \notin\operatorname{Im}^{\rm idx}(\sigma_6).
$$

### Theorem 3.5 (fixed-n=6 entry-section descent)

For every synchronizing collision-rooted binary rank-five defect $d$, the word
$\sigma_6(d)$ is an activated rank-five-to-rank-four entry, and its endpoint
admits a local Type-I or Type-II macro descent into $P_{\le3}$.

Partition the indexed graph into its Type-I-admitting and genuinely
Type-II-only parts. More precisely,

$$
 \operatorname{Im}^{\rm idx}(\sigma_6)
 =\operatorname{Im}^{\rm idx}_{I}(\sigma_6)
 \sqcup
 \operatorname{Im}^{\rm idx}_{II\setminus I}(\sigma_6),
 \qquad
 \left(
 |\operatorname{Im}^{\rm idx}_{I}(\sigma_6)|,
 |\operatorname{Im}^{\rm idx}_{II\setminus I}(\sigma_6)|
 \right)=(1700,4).
 \tag{3.5}
$$

The four Type-II-only indexed defects are
`014320`, `032140`, `102503`, and `403205` (listed in one-line image
notation on $\mathbb Z/6\mathbb Z$). They realize two mechanisms, each
occurring twice:

$$
\begin{array}{c|c|c}
\text{source partition}&\text{first fusion}&\text{repayment fusion}\\
\hline
(2,2,1,1)&1+2\to3&3+2\to5\\
(3,1,1,1)&1+1\to2&3+2\to5.
\end{array}
 \tag{3.6}
$$

Both displayed mechanisms terminate at partition $(5,1)$ in the exact set
$P_2$, with total surpluses respectively

$$
 14-(\ell_1+\ell_2)
 \qquad\text{and}\qquad
 12-(\ell_1+\ell_2).
$$

The finite certificates enumerate the 1,800 rooted defects and check
either preservation of $\mathcal A$ or $\mathcal E$, or an activated
entry and a legal descent into $P_{\le3}$ with a reset tail. For the four
Type-II-only defects, the negative certificates exhaust the possible
Type-I exits within their surplus budget. The counts apply to the
indexed section graph, and the descent claim is existential. For example,
`102503` has a receipt ending at $(4,2)$ as well as the $(5,1)$ receipt
used in (3.6).

### Remark 3.6 (why the entry is selected)

The fixed-scope hierarchy is strict:

$$
 \text{state gate}
 <\text{typed activation}
 <\text{typed section choice}.
 \tag{3.7}
$$

Reachability and activation each admit rank-four endpoints without local
descent. The intrinsic section selects an entry admitting descent for
each of the 1,704 synchronizing rooted actions.

## 4. Indexed Sections and Completion Relations

### Definition 4.1 (source-rank convention and inherited section chain)

For ambient size `n`, a typed source-rank-`r` context is written

$$
 C_r=(A,d,\mu_r,\chi_r),
$$

where $A=(Q,\{p,d\})$ is the rooted action, $\mu_r$ has rank $r$, and $\chi_r$
records the labelled packet placement, activation ancestry, and source roles
needed by the local admissible relation. The subscript of
$\Sigma_r^{(n)}$ is always the **source rank**, while the superscript is the
ambient cardinality. Thus a selected block

$$
 B=\Sigma_r^{(n)}(C_r)
$$

has rank-`r-1` endpoint, and the endpoint context
$\operatorname{End}(C_r,B)$ inherits the endpoint mass, labelled packets, and
the fresh/parent packet data of the selected fusion. In particular,

$$
 \Sigma_5^{(6)}=\sigma_6,
 \qquad
 \Sigma_6^{(7)}:6\to5,
 \qquad
 \Sigma_5^{(7)}:5\to4.
$$

For an admissible source-addressed macro block `B`, let

$$
 \kappa(B)=
 (\ell(B),\operatorname{type}(B),w_1(B),w_2(B),
   \rho(B),\mu_{\operatorname{end}B})
$$

in lexicographic order, where Type I precedes Type II, $w_2(B)$ is empty
for Type I, and $\rho(B)$ is the ordered tuple of parent coordinates at
the first fusion.

For a rooted synchronizing defect at $n=7$, start with

$$
 C_6(d)=(A_d,d,\mu_d,\chi_6(d)),
 \qquad \mu_d=d_*\mathbf1,
$$

where $\chi_6(d)$ is the labelled kernel-image packet placement. The two
future-free selectors are defined as follows.

1. **Rank-six selector.** $\Sigma_6^{(7)}$ forms all activated,
   endpoint-normalized Type-I blocks from $\mu_d$ to rank five and selects the
   $\kappa$-least block. For the intrinsic predecessor idempotent only, it
   selects the declared oriented return $p^6d$.
2. **Rank-five selector.** First form

   $$
   C_5(d)=\operatorname{End}
   \bigl(C_6(d),\Sigma_6^{(7)}(C_6(d))\bigr).
   $$

   Then $\Sigma_5^{(7)}$ forms the complete endpoint-normalized admissible
   macro relation, restricts it to blocks ending at rank four, and selects its
   $\kappa$-least member. Every block in this restricted relation is Type I:
   a Type-II block contains two strict drops and bypasses rank four.

Thus the inherited chain is

$$
 C_6(d)
 \xrightarrow{\ \Sigma_6^{(7)}\ }
 C_5(d)
 \xrightarrow{\ \Sigma_5^{(7)}\ }
 C_4(d).
$$

Both choices use the current rooted action, mass, ancestry, and local
admissible relation, without testing later descent. The predecessor
correction occurs only in $\Sigma_6^{(7)}$.

Let $\mathcal C_5^{(7)}$ be the complete finite set of inherited contexts
$C_5(d)$ generated by this first selector in the declared $n=7$ scope. The second
selector defines the indexed graph

$$
 \operatorname{Im}^{\rm idx}(\Sigma_5^{(7)})
 =\{(C,\operatorname{end}(\Sigma_5^{(7)}(C))):
       C\in\mathcal C_5^{(7)}\}.
$$

The [version 1.0 census](https://doi.org/10.5281/zenodo.22853891)
enumerates 15,120 indexed contexts. Contexts with equal mass endpoints
retain their source indices.

For an indexed checkpoint

$$
 X=(C,C_4)\in\operatorname{Im}^{\rm idx}(\Sigma_5^{(7)}),
$$

let $\mathcal R_4^{(7)}(X)$ be the complete source-addressed relation of legal
Type-I and Type-II completion receipts from $C_4$ into $P_{\le3}$.
Choosing one receipt per context, the census gives 14,936 Type-I and 184
Type-II receipts. To count which types are available, define instead

$$
 \begin{aligned}
 \mathcal G_I^{(7)}
 &=\{X:\mathcal R_4^{(7)}(X)\text{ contains a Type-I receipt}\},\\
 \mathcal G_{II\setminus I}^{(7)}
 &=\{X:\mathcal R_4^{(7)}(X)\text{ contains no Type-I receipt but contains a
 Type-II receipt}\}.
 \end{aligned}
$$

Then

$$
 \operatorname{Im}^{\rm idx}(\Sigma_5^{(7)})
 =\mathcal G_I^{(7)}\sqcup\mathcal G_{II\setminus I}^{(7)},
 \qquad
 (|\mathcal G_I^{(7)}|,|\mathcal G_{II\setminus I}^{(7)}|)
 =(15093,27).
 \tag{4.1}
$$

The extremal carrier of Sections 5--8 is the 35-context cell of this graph
in which both selected section blocks are $p^2d$, the inherited rank-five
partition is $(2,2,1,1,1)$, $\Sigma_5^{(7)}$ fuses $1+1$ with length three and
surplus zero, and the resulting rank-four partition is $(2,2,2,1)$ with the
$F_4/K_d$ incidence of Section 5.

### Definition 4.2 (completion interface)

Here the relation is attached to one typed context and ranges over
source-addressed receipts. Paper XXIV [@paper24] instead uses relations on
patches and studies reconstruction by natural joins.

A completion interface assigns each typed rank-$r$ context $C$ a finite
menu of role conditions. Its realized relation $\mathcal R_r(C)$ consists
of the concrete receipts represented by the menu, retaining tied words
when receipt data do not factor through the endpoint. The menu is
*future-free*: its definition
uses the context and the local corridor data without testing later descent
or reset reachability. It certifies descent at $C$ if

$$
 \exists B\in\mathcal R_r(C):
 B\text{ is admissible and descends}.
 \tag{4.2}
$$

### Theorem 4.3 (lossy mass-endpoint quotient)

Let $W_{\min}$ be the complete fixed-endpoint shortest-word relation on
unit strict exits from the carrier specified below, and let

$$
 q:W_{\min}\to\mathcal E
$$

forget the word while retaining only its mass endpoint. For the observable
$R$ of the fused parent packets, the factorization criterion

$$
 q(w_1)=q(w_2)\Longrightarrow R(w_1)=R(w_2)
 \tag{4.3}
$$

fails in the following family for every $n \ge 7$.

**Setup.** For an ambient size $n \ge 7$, let $Q = \mathbb Z/n\mathbb Z$, let
$p(i) = i + 1 \pmod n$, and let $d_n : Q \to Q$ be the collision-rooted
rank-$(n-1)$ defect obtained from the identity by collapsing $n - 1 \mapsto 0$
and transposing $n - 3 \leftrightarrow n - 2$:

$$
 d_n(x) = \begin{cases}
   0 & x = n - 1, \\
   n - 2 & x = n - 3, \\
   n - 3 & x = n - 2, \\
   x & \text{otherwise.}
 \end{cases}
 \tag{4.3a}
$$

Equivalently, $d_n = (0, 1, \dots, n-4, n-2, n-3, 0)$ with binary kernel
$K_{d_n} = \{0, n-1\}$ and collision image $0$. From the uniform initial mass
$\mathbf 1$, define the rank-$(n-3)$ carrier state by the two-$p^2d$ recursion
$w_{\mathrm{carr}} = d\,p^2\,d\,p^2\,d$:

$$
 \mu_0^{(n)} = (d_n \circ p^2 \circ d_n \circ p^2 \circ d_n)_* \mathbf 1.
$$

For any word $w \in \{p, d\}^*$, its source-addressed packet at coordinate
$c \in Q$ is the preimage fiber

$$
 \Pi_n(w, c) = \{ s \in Q : (w_{\mathrm{carr}} w)(s) = c \}.
$$

A word $w = w_{\mathrm{pre}} \ell$ ($\ell \in \{p, d\}$) is a *unit strict
exit* from $\mu_0^{(n)}$ to a mass endpoint $\mu_t$ if every prefix of
$w_{\mathrm{pre}}$ preserves rank $n - 3$, $w_* \mu_0^{(n)} = \mu_t$, and
$r(\mu_t) = n - 4$; it is *endpoint-shortest* if its length is minimal among
all unit strict exits from $\mu_0^{(n)}$ to $\mu_t$.

**Statement.** *For every $n \ge 7$, in the single-defect circular automaton
$(Q, \{p, d_n\})$, there exist a rank-$(n-4)$ mass endpoint $\mu_t^{(n)}$ and
two tied endpoint-shortest strict exits $w_1^{(n)}, w_2^{(n)}$ from
$\mu_0^{(n)}$ to $\mu_t^{(n)}$ such that
$\Pi_n(w_1^{(n)}, 0) \ne \Pi_n(w_2^{(n)}, 0)$. Consequently, neither the
final source-addressed packet partition nor the unordered pair of parent
packets fused at the final step factors through the mass endpoint quotient
$q : W_{\min} \to \mathcal E$ on endpoint-shortest strict exits. For the
designated endpoint constructed below, Corollary 4.4 classifies the complete
fiber $W_{\min}(\mu_t^{(n)})$.*

**Proof.**

**Part 1: Explicit witnesses for all $n \ge 9$.** For all $n \ge 8$, direct
evaluation of $w_{\mathrm{carr}} = d\,p^2\,d\,p^2\,d$ gives

$$
 \mu_0^{(n)}(y) = \begin{cases}
   2 & y \in \{0, 2, 4\}, \\
   0 & y \in \{1, 3, n-1\}, \\
   1 & \text{otherwise.}
 \end{cases}
$$

For all $n \ge 9$, define the pre-exit mass state

$$
 \mu_{\mathrm{pre}}^{(n)}(y) = \begin{cases}
   2 & y \in \{3, 4, 6\}, \\
   0 & y \in \{1, 2, 5\}, \\
   1 & \text{otherwise,}
 \end{cases}
$$

and target mass endpoint $\mu_t^{(n)} = (d_n)_* \mu_{\mathrm{pre}}^{(n)}$
(which has rank $n - 4$, since $\mu_{\mathrm{pre}}^{(n)}(0) =
\mu_{\mathrm{pre}}^{(n)}(n-1) = 1 > 0$). Set

$$
 w_1^{(n)} = p^{n-1}\,d\,d\,p^3\,d,
 \qquad
 w_2^{(n)} = p\,d\,p^{n-2}\,d\,p^3\,d,
 \tag{4.3b}
$$

each of length $n + 5$. Along $w_1^{(n)}$, $p^{n-1}$ places mass $0$ at
coordinate $0$ (from $1$), so the first $d$ preserves rank (moving mass $2$
from $n-1$ to $0$ and swapping $(1, 0) \to (0, 1)$ at $(n-3, n-2)$, leaving
$n-1$ empty), the second $d$ preserves rank and swaps $(0, 1)$ back to $(1, 0)$,
$p^3$ shifts to $\mu_{\mathrm{pre}}^{(n)}$, and the final $d$ merges the two
mass-$1$ packets at $0$ and $n-1$ into $\mu_t^{(n)}$. Along $w_2^{(n)}$, $p$
places mass $0$ at $0$ (from $n-1$), the first $d$ moves mass $1$ from $n-1$ to
$0$ while preserving rank, $p^{n-2}$ places mass $0$ at $0$ (from $2$) and
$(0, 1)$ at $(n-3, n-2)$, the second $d$ moves mass $2$ from $n-1$ to $0$ and
swaps $(0, 1) \to (1, 0)$, $p^3$ reaches $\mu_{\mathrm{pre}}^{(n)}$, and the
final $d$ yields $\mu_t^{(n)}$.

To verify packet separation for all $n \ge 9$, track the atom $s = n - 8 \in Q$.
Under $w_{\mathrm{carr}}$, since $n-8, n-6, n-4 \notin \{n-3, n-2, n-1\}$,
every $d$ fixes the atom, giving $w_{\mathrm{carr}}(n-8) = n - 4$. Then:

- Under $w_1^{(n)}$: $n-4 \xrightarrow{p^{n-1}} n-5 \xrightarrow{d} n-5
  \xrightarrow{d} n-5 \xrightarrow{p^3} n-2 \xrightarrow{d} n-3 \ne 0$, so
  $n - 8 \notin \Pi_n(w_1^{(n)}, 0)$ ($w_1^{(n)}$ fuses $\{n-7\}$ with
  $\{n-6\}$).
- Under $w_2^{(n)}$: $n-4 \xrightarrow{p} n-3 \xrightarrow{d} n-2
  \xrightarrow{p^{n-2}} n-4 \xrightarrow{d} n-4 \xrightarrow{p^3} n-1
  \xrightarrow{d} 0$, so $n - 8 \in \Pi_n(w_2^{(n)}, 0)$ ($w_2^{(n)}$ fuses
  $\{n-8\}$ with $\{n-7\}$).

Hence $\Pi_n(w_1^{(n)}, 0) \ne \Pi_n(w_2^{(n)}, 0)$, and since $\Pi_n(w, 0)$
is the union of the two parent packets fused by the final $d$, the unordered
fused parent packet pairs also differ.

**Part 2: Concrete witnesses for $n = 7$ and $n = 8$.**
- For $n = 7$ ($d_7 = (0,1,2,3,5,4,0)$, $\mu_0^{(7)} = (2,0,2,0,1,2,0)$,
  $\mu_t^{(7)} = (4,0,0,2,1,0,0)$): $w_1^{(7)} = p^5 d p^3 d$ and
  $w_2^{(7)} = d p d p^2 d p^3 d$ both have length $10$, are unit strict exits
  to $\mu_t^{(7)}$, and $0 \in \Pi_7(w_1^{(7)}, 0) \setminus
  \Pi_7(w_2^{(7)}, 0)$ (fusing $\{0,6\} + \{2,3\}$ vs. $\{2,3\} + \{4,5\}$).
- For $n = 8$ ($d_8 = (0,1,2,3,4,6,5,0)$, $\mu_0^{(8)} = (2,0,2,0,2,1,1,0)$,
  $\mu_t^{(8)} = (3,1,0,0,2,2,0,0)$): $w_1^{(8)} = p^6 d p d p^3 d$ and
  $w_2^{(8)} = p^5 d p^6 d$ both have length $13$, are unit strict exits to
  $\mu_t^{(8)}$, and $0 \in \Pi_8(w_2^{(8)}, 0) \setminus \Pi_8(w_1^{(8)}, 0)$
  (fusing $\{3,4\} + \{2\}$ vs. $\{2\} + \{0,7\}$). A third shortest exit
  $w_3^{(8)} = (pd)^4 p^4 d$ has the same length and endpoint, and
  $\Pi_8(w_3^{(8)}, 0) = \{1,3,4\}$. The three coordinate-$0$ packets are
  $\{2,3,4\}$, $\{0,2,7\}$, and $\{1,3,4\}$.

**Part 3: Symbolic shortest-length lower bound for all $n \ge 10$.** Let
$w = w_{\mathrm{pre}} \ell$ be any unit strict exit from $\mu_0^{(n)}$ to
$\mu_t^{(n)}$. Since $p$ preserves rank, $\ell = d$, and the pre-exit state
$\mu' = (w_{\mathrm{pre}})_* \mu_0^{(n)}$ satisfies $\mu'(0) > 0$,
$\mu'(n-1) > 0$, and $(d_n)_* \mu' = \mu_t^{(n)}$. Because
$\mu'(0) + \mu'(n-1) = \mu_t^{(n)}(0) = 2$ with both summands positive, we
have $\mu'(0) = \mu'(n-1) = 1$; since $d_n$ is bijective on
$\{1, \dots, n-2\}$, this forces $\mu' = \mu_{\mathrm{pre}}^{(n)}$ uniquely.

Define the lifted token step $L_n : \{p, d\} \times \mathbb N \to \mathbb N$
by

$$
 L_n(p, x) = x + 1, \qquad
 L_n(d, x) = \begin{cases}
   x + 1 & x \bmod n \in \{n-3, n-1\}, \\
   x - 1 & x \bmod n = n - 2, \\
   x & \text{otherwise,}
 \end{cases}
$$

and write $L_n(u, x)$ for its fold over $u \in \{p, d\}^*$. Along any
rank-preserving step $\ell$, a mass-$2$ packet at $x \bmod n$ moves cleanly to
$L_n(\ell, x) \bmod n$ (for $\ell = d$, rank preservation implies
$\mu(0) = 0$ or $\mu(n-1) = 0$). Since $\mu_0^{(n)}$ has mass $2$ at
$\{0, 2, 4\}$ and $\mu_{\mathrm{pre}}^{(n)}$ has mass $2$ only at
$\{3, 4, 6\}$, the three lifted endpoints
$a = L_n(w_{\mathrm{pre}}, 0)$, $b = L_n(w_{\mathrm{pre}}, 2)$, and
$c = L_n(w_{\mathrm{pre}}, 4)$ all have residues modulo $n$ in $\{3, 4, 6\}$.

Define the potential $\Phi_n : \mathbb N \to \mathbb N$ for $x = qn + r$
($0 \le r < n$) by

$$
 \Phi_n(qn + r) = q(n - 2) + \min(r, n - 3) + \mathbf 1_{r = n - 1}.
 \tag{4.3c}
$$

Direct case analysis on $r = x \bmod n$ establishes four exact properties:
(1) *exact $d$-invariance*, $\Phi_n(L_n(d, x)) = \Phi_n(x)$;
(2) *$p$-step bound*, $\Phi_n(L_n(p, x)) \le \Phi_n(x) + 1$, whence
$\Phi_n(L_n(u, x)) \le \Phi_n(x) + |u|_p$;
(3) *barrier*, $x \ge n - 3 \implies L_n(\ell, x) \ge n - 3$ for both
$\ell \in \{p, d\}$, so $L_n(u, x) < n - 3$ implies the trajectory stays
below $n - 3$ throughout $u$ and $L_n(u, x) = x + |u|_p$; and
(4) *speed limit*, $L_n(u, x) \le x + |u|$.

Suppose for contradiction that $|w_{\mathrm{pre}}| \le n + 3$. Since
$n \ge 10$, we have $6 < n - 3$.

- *Case A: $\min(a, b, c) < n - 3$.* Choose $x_0 \in \{0, 2, 4\}$ with
  $L_n(w_{\mathrm{pre}}, x_0) < n - 3$. By the barrier property,
  $x_0 + |w_{\mathrm{pre}}|_p \in \{3, 4, 6\}$, so $|w_{\mathrm{pre}}|_p \le 6$.
  Hence for every $y_0 \in \{0, 2, 4\}$,
  $\Phi_n(L_n(w_{\mathrm{pre}}, y_0)) \le 4 + 6 = 10$. If any
  $L_n(w_{\mathrm{pre}}, y_0) \ge n$, then its residue in $\{3, 4, 6\}$ would
  force $\Phi_n(L_n(w_{\mathrm{pre}}, y_0)) \ge (n - 2) + 3 = n + 1 \ge 11$,
  contradiction. Thus $a, b, c < n$, and since $6 < n - 3$, all three lie below
  $n - 3$. By the barrier property,
  $\{|w_{\mathrm{pre}}|_p,\; |w_{\mathrm{pre}}|_p + 2,\;
  |w_{\mathrm{pre}}|_p + 4\} \subseteq \{3, 4, 6\}$, which is impossible
  because a span-$4$ arithmetic progression cannot fit inside $\{3, 4, 6\}$.
- *Case B: $a, b, c \ge n - 3$.* Since $a \bmod n \in \{3, 4, 6\}$ and
  $6 < n - 3$, we have $a \ge n + 3$. By the speed limit,
  $n + 3 \le a \le |w_{\mathrm{pre}}| \le n + 3$, forcing
  $|w_{\mathrm{pre}}| = n + 3$ and $a = n + 3$. Every letter $\ell_i$
  ($0 \le i \le n + 2$) must therefore satisfy $L_n(\ell_i, i) = i + 1$, which
  forces $\ell_i = p$ for all $i \notin \{n - 3, n - 1\}$. Thus
  $w_{\mathrm{pre}} = p^{n-3}\,\alpha\,p\,\beta\,p^3$ with
  $\alpha, \beta \in \{p, d\}$. Single-coordinate evaluation eliminates all
  four words for every $n \ge 10$:
  - $(\alpha, \beta) = (p, p)$: mass at $5$ is $\mu_0^{(n)}(2) = 2 \ne 0$;
  - $(\alpha, \beta) = (p, d)$: mass at $0$ is $\mu_0^{(n)}(n-1) = 0 \ne 1$;
  - $(\alpha, \beta) = (d, p)$: mass at $5$ is
    $\mu_0^{(n)}(3) + \mu_0^{(n)}(2) = 2 \ne 0$;
  - $(\alpha, \beta) = (d, d)$: mass at $5$ is $\mu_0^{(n)}(4) = 2 \ne 0$.

Therefore $|w_{\mathrm{pre}}| \ge n + 4$ and $|w| \ge n + 5$.

**Part 4: Distance certificates for $n \in \{7, 8, 9\}$.**
For $n \in \{7, 8, 9\}$ with target shortest strict-exit lengths
$L \in \{10, 13, 14\}$, the reachable rank-$(n-3)$ plateau within distance
$\le L - 2$ from $\mu_0^{(n)}$ has $80$, $216$, and $212$ states,
respectively. Assign BFS distance to each of these states and $L-1$
elsewhere. The resulting potential satisfies
$h(\mu_0^{(n)}) = 0$, $h(\ell_* \mu) \le h(\mu) + 1$ for every
rank-preserving step $\ell \in \{p, d\}$, and $(d_n)_* \mu \ne \mu_t^{(n)}$
whenever $h(\mu) \le L - 2$ and $(d_n)_* \mu$ drops rank. Induction on
$|w_{\mathrm{pre}}|$ yields $|w| \ge L$.

**Part 5: Complete shortest-exit fibers.** Parts 1--4 produce tied witnesses
and the matching length lower bound. The same designated endpoints in fact
admit a complete classification of $W_{\min}(\mu_t^{(n)})$.

For $n \in \{7, 8, 9\}$, retain every shortest parent in the rank-$(n-3)$
plateau BFS, rather than one representative, and collect every strict exit
of length $L$. The resulting fibers are exactly the manuscript witnesses:
two words for $n=7$ and $n=9$, and the three words of Part 2 for $n=8$.

For $n \ge 10$, let $u$ be the pre-exit part of any shortest exit to
$\mu_t^{(n)}$. Part 3 gives $|u| = n+4$. Write $a = L_n(u, 0)$. The Case A
argument of Part 3 uses only $|u|_p \le 6$ and the potential bound, so it
still excludes $\min(a,b,c) < n-3$ at length $n+4$. Hence $a \ge n+3$. The
speed limit gives $a \le n+4$, so $a \in \{n+3, n+4\}$.

If $a = n+4$, every step advances the lifted token by $1$. If $a = n+3$,
exactly one step has displacement $0$ and every other step advances by $1$.
On an advancing step, both letters advance only at residues $n-3$ and
$n-1$; every other residue forces the letter $p$. Write the two free
letters as $\alpha, \beta \in \{p, d\}$. The no-stall case is therefore
$u = p^{n-3}\,\alpha\,p\,\beta\,p^4$.

A stall can occur only at a residue where some letter has displacement $0$,
hence not at residues $n-3$, $n-2$, or $n-1$. After a stall the lifted
token remains at the same position, so the next letter is read at that
same residue. If the stall occurs before the first visit to $n-3$, the
prefix is $p^s$ and the stall letter is $d$.
The initial empty slots are $\{1, 3, n-1\}$. After $p^s$, those slots
occupy $\{1+s, 3+s, n-1+s\}$. Rank preservation of the stall requires that
$0$ or $n-1$ be empty, which holds for $s \in \{0, 1, \dots, n-4\}$ only
when $s \in \{0, 1, n-4\}$. After the token has passed $n-1$, the remaining
stall positions are $s \in \{n, n+1, n+2, n+3\}$. The candidate set
therefore consists of
$$
4\bigl(1+3+4\bigr) = 32
$$
symbolic templates, independently of $n$.

The two surviving pre-exit words are the prefixes of (4.3b): stall $1$ with
$\alpha\beta = pd$ recovers $w_2^{(n)}$, and stall $n$ with
$\alpha\beta = pd$ recovers $w_1^{(n)}$. The other thirty templates fail
by an intermediate rank drop or by a single mismatched pre-exit coordinate:

| stall | $pp$ | $pd$ | $dp$ | $dd$ |
| --- | --- | --- | --- | --- |
| none | $1:1\ne 0$ | $2:1\ne 0$ | $1:1\ne 0$ | $3:0\ne 2$ |
| $0$ | $1:1\ne 0$ | $0:0\ne 1$ | $4:0\ne 2$ | $0:0\ne 1$ |
| $1$ | $2:1\ne 0$ | $w_2^{(n)}$ | $0:0\ne 1$ | $0:0\ne 1$ |
| $n-4$ | $1:1\ne 0$ | rank drop | $2:2\ne 0$ | $0:2\ne 1$ |
| $n$ | $1:1\ne 0$ | $w_1^{(n)}$ | $0:0\ne 1$ | $0:0\ne 1$ |
| $n+1$ | $2:1\ne 0$ | $2:1\ne 0$ | $4:0\ne 2$ | $5:2\ne 0$ |
| $n+2$ | rank drop | $0:0\ne 1$ | $0:0\ne 1$ | $0:0\ne 1$ |
| $n+3$ | rank drop | $1:1\ne 0$ | rank drop | $5:2\ne 0$ |

A cell $y:m\ne m'$ records a mismatch at coordinate $y$ against
$\mu_{\mathrm{pre}}^{(n)}$. For $10\le n\le99$ the table is checked by
integer evaluation. For $n\ge100$, represent each state by its exceptions
to mass one, using signed coordinates modulo $n$. The source exceptions
lie in $[-1,4]$. A long run $p^{n-3}$ or $p^{n-4}$ shifts those
coordinates by $-3$ or $-4$, respectively. The sum of the absolute
rotation shifts in any template is at most 11. A defect changes only
coordinates $0,-1,-2,-3$: it adds the mass at $-1$ to that at $0$,
empties $-1$, and exchanges $-2$ and $-3$. A rank drop occurs exactly when
both $0$ and $-1$ were occupied.

All exception coordinates consequently stay in $[-15,15]$. Their
residues are distinct throughout the range $n\ge100$, and the target
exceptions are fixed in the same signed coordinates. Each template thus
has a single exact evaluation for the entire range, giving the same
table as for the finitely many smaller $n$. The two surviving
prefixes, with the final $d$ restored, give
$$
W_{\min}(\mu_t^{(n)}) = \{w_1^{(n)}, w_2^{(n)}\}
\qquad (n \ge 9).
$$
$\square$

### Corollary 4.4 (Exact shortest-exit fiber)

*For the designated endpoint $\mu_t^{(n)}$ of Theorem 4.3,*
$$
\bigl|W_{\min}(\mu_t^{(n)})\bigr|
= 2 + \mathbf 1_{\{n=8\}}
\qquad (n \ge 7).
$$
*On this fiber the map $w \mapsto \Pi_n(w, 0)$ is injective. For $n \ge 9$
this is the packet separation of Part 1. For $n=7$ and $n=8$ the displayed
packets are distinct. Any deterministic summary that retains the fused
packet identity on this designated fiber must therefore distinguish two
states, and three states when $n=8$. A fixed-length binary encoding of that
distinction needs at least one extra bit, and two extra bits when $n=8$.*

### Remark 4.5 (n=7 canonical relation profile)

In the $n=7$ extremal carrier analyzed in Sections 5--8, replacing one BFS
representative per endpoint by the complete fixed-endpoint shortest-word
relation simplifies the canonical relation profile to

$$
 72=61_{\rm direct}+5_{\rm one\text{-}return}+1_{\rm OC}+5_{\rm bad}.
 \tag{4.5}
$$

Equation (4.5) is the finite census of version 1.0. Sections 6 and 7 prove
the descent statement by giving the relevant exclusions and constructors.

## 5. The Extremal n=7 Carrier

Let

$$
 Q=\mathbb Z/7\mathbb Z,
 \qquad p(i)=i+1,
 \qquad K_d=\{0,6\},
$$

and write

$$
 d=(0,\pi(1),\ldots,\pi(5),0),
 \qquad \pi\in S_5.
$$

Consider the inherited extremal rank-four carrier of partition `(2,2,2,1)`
created by two `p^2d` returns. Its local action is parameterized by

$$
 (h,\alpha,\beta)\in\{3,4,5\}\times S_3\times S_2.
 \tag{5.1}
$$

Set

$$
 \lambda(1)=1,
 \qquad \lambda(2)=2,
 \qquad \lambda(3)=h,
 \qquad \alpha(j)=\pi(\lambda(j)).
$$

### Lemma 5.1 (carrier reconstruction)

The triple $(h,\alpha,\beta)$ uniquely determines $\pi$. Explicitly,

$$
 \pi(1)=\alpha(1),
 \qquad
 \pi(2)=\alpha(2),
 \qquad
 \pi(h)=\alpha(3).
 \tag{5.2}
$$

If $\{u,v\}=\{3,4,5\}\setminus\{h\}$ with $u<v$, then

$$
 \begin{array}{ll}
 \beta=I:&(\pi(u),\pi(v))=(4,5),\\
 \beta=S:&(\pi(u),\pi(v))=(5,4).
 \end{array}
 \tag{5.3}
$$

The ambient 36 carrier actions are therefore exactly

$$
 \mathcal C_{\rm amb}^{(7)}
 =\{3,4,5\}\times S_3\times S_2.
$$

Define the predecessor boundary and selected extremal carrier by

$$
 \mathcal C_{\rm pred}^{(7)}=\{(3,e,I)\},
 \qquad
 \mathcal C_{\rm sel}^{(7)}
 =\mathcal C_{\rm amb}^{(7)}\setminus\mathcal C_{\rm pred}^{(7)}.
 \tag{5.4}
$$

Thus the 36 oriented parameter cells are the disjoint union of the
35-context selected carrier and one predecessor section exception. Sections
6--8 analyze $\mathcal C_{\rm sel}^{(7)}$; the excluded predecessor cell is
retained only as an adjacent boundary case.

### Lemma 5.2 (packet recursion)

Let `F_4` be the packet created by the selected rank-five-to-rank-four return,
let $D_1,D_2$ be the other mass-two packets, and let $s$ be the singleton.
Their rooted coordinates are

$$
 F_4=0,
 \qquad D_1=\alpha(2),
 \qquad D_2=\pi(\alpha(2)+2),
 \qquad s=\pi(\alpha(3)+2).
 \tag{K}
$$

All coordinates are taken modulo seven, and $D_1,D_2$ are ordered by
ancestry. Under $w_{\mathrm{carr}}=d\,p^2\,d\,p^2\,d$, the initial
packet $\{0,6\}$ first lies at $0$, then at $\alpha(2)$ after the first
return, and finally at $D_2=\pi(\alpha(2)+2)$. The first return fuses
the atoms in $d^{-1}(\{4,5\})$ at $0$; the next return carries this
packet to $D_1=\alpha(2)$. The second return fuses the packets entering
$0$ and $6$ at $F_4=0$, and sends the remaining singleton from
$\alpha(3)$ to $s=\pi(\alpha(3)+2)$.

### Definition 5.3 (moved-slot relation)

For $j\in\operatorname{Mov}(\alpha)=\{i:\alpha(i)\ne i\}$, let $W_j(C)$ be the complete relation of
role-compatible, endpoint-normalized heavy-comb associations in which the
incoming mass-two packet traverses the tagged edge

$$
 \lambda(j)\xrightarrow{d}\alpha(j)
$$

during its own fusion corridor. Each corridor is shortest among strict
exits to its mass endpoint, and all ties are retained. Let
$\operatorname{Land}_1(W_j)$ be the subrelation with final singleton
offset one.

## 6. Canonical Five-Cell Elimination

The offset-one exclusions are determined by exhausting the canonical menu
at five parameter cells. The
[Five-Cell Elimination Supplement](https://github.com/dooven-prime/rime-lite/blob/paper27-v2.0/papers/paper27/paper27_v2_five_cell_supplement.pdf)
gives the finite calculations for Lemmas 6.1--6.4 and Corollary 6.5.

### 6.1 Typed shallow states

A post-tag state is

$$
 \widehat X=(X_{\rm place},c,\text{incoming role},k,\delta,
 \text{labelled corridor source}),
 \tag{6.1}
$$

where $c$ is the corridor index, $k$ is the marked-prefix length, and $\delta$
is the accounting state needed by later admission. Prefixes may be quotiented
only after they induce the same typed state and the same normalization and
accounting semantics.

The five menu-bad parameter cells are

$$
 \mathfrak B=
 \{(132,2,3,I),(213,2,3,I),(213,2,3,S),
   (213,2,4,I),(321,3,3,I)\}.
 \tag{6.2}
$$

Here $\alpha$ is written in one-line notation on the three low slots.

### Lemma 6.1 (empty shallow cell)

For direct and one-return germs, equivalently post-tag depth $r\in\{0,1\}$,

$$
 \mathcal X^{\rm sh}_3(321;h=3,\beta=I)=\varnothing.
 \tag{6.3}
$$

The two corridor roles fail for different reasons. A first-corridor mark makes
every candidate violate the two-corridor accounting bound
$\ell_1+\ell_2\le20$; a second-corridor mark violates fixed-endpoint
minimality. No landing test is used.

The superscript `sh` is essential. The full tagged relation is nonempty and
contains a depth-two endpoint-shortest representative. Thus (6.3) is an
empty canonical shallow-menu relation, not an empty full relation.

### Lemma 6.2 (back-solving exhaustion)

For the four nonempty cells in (6.2), solving the typed reverse constraints
gives

$$
 \bigsqcup_b\operatorname{Sol}_{BT}(b)
 =\{\widehat X_1,\ldots,\widehat X_{17}\}.
 \tag{6.4}
$$

The reverse calculation starts from the terminal fusion roles, uses unique
reverse rotations, and branches under `d^{-1}` only at the collision image.
Every rejected branch has one of four declared reasons:

$$
 \begin{aligned}
 E&=\text{early fusion}, & R&=\text{role violation},\\
 N&=\text{fixed-endpoint nonminimality}, &
 A&=\text{debt or length violation}.
 \end{aligned}
$$

The 18 prefixes give 17 states because two prefixes induce the same
$\widehat X_5$ with the same normalization and accounting conditions
(Supplement, Section S.2).

### Lemma 6.3 (return admission)

For a typed state $\widehat X$, let $Q^{\rm kin}(\widehat X)$ be the rotations
satisfying the rank-preserving and role-preserving kinematic equations. Let
$N(\widehat X,q)$ and $A(\widehat X,q)$ denote fixed-endpoint normalization and
accounting admission.
Then, row by row,

$$
 Q(\widehat X_i)
 =\{q\in Q^{\rm kin}(\widehat X_i):
       N(\widehat X_i,q)=A(\widehat X_i,q)=1\}.
 \tag{6.5}
$$

The rows in Supplement Section S.3 give both accounting-only and
normalization-only rejections, so neither condition implies the other.

### Lemma 6.4 (heavy-pair exit exhaustion)

The first-corridor branches in (6.4)-(6.5) produce five typed rank-three
states $Y_k$. Define

$$
 \mathcal E(Y_k)
 =\{w:w\text{ is an admissible endpoint-normalized strict
 heavy-pair exit from }Y_k\}.
 \tag{6.6}
$$

Supplement Section S.4 lists each full set $\mathcal E(Y_k)$ by enumerating
tied shortest strict exits to each endpoint and then applying the
heavy-pair and debt conditions.

For a passive singleton at coordinate `t`, define the image relation

$$
 \Gamma(Y_k,t)=\{w(t):w\in\mathcal E(Y_k)\}.
 \tag{6.7}
$$

The five exact images are

$$
\begin{aligned}
 \Gamma(Y_1,4)&=\{2,4,5\},\\
 \Gamma(Y_2,5)&=\{2,4,5\},\\
 \Gamma(Y_3,5)&=\{3,4,5\},\\
 \Gamma(Y_4,5)&=\{2,3,5\},\\
 \Gamma(Y_5,5)&=\{3,5\}.
\end{aligned}
 \tag{6.8}
$$

These are passive images of the exit sets, taken after the sets have been
determined.

### Corollary 6.5 (five negative spectra)

The complete direct and one-return landing spectra at the cells in
$\mathfrak B$ are

| cell | direct spectrum | one-return spectrum |
| --- | --- | --- |
| `132/2,(3,I)` | `{2,4,5}` | `{2,4,5}` |
| `213/2,(3,I)` | `{3,4,5}` | `{4}` |
| `213/2,(3,S)` | `{4}` | empty |
| `213/2,(4,I)` | `{2,3,4,5}` | `{3,5}` |
| `321/3,(3,I)` | empty | empty |

Offset one is absent in every row, and the Orbit-Closure constructor is
inapplicable at these five cells.

## 7. Low Transport

Call a moved direction `j` menu-good if a sound direct, one-return, or
Orbit-Closure constructor supplies a member of `W_j(C)` landing at offset one.
Constructor soundness gives only the implication needed below:

$$
 \operatorname{MenuGood}_j
 \Longrightarrow
 \operatorname{Land}_1(W_j)\ne\varnothing.
 \tag{7.1}
$$

Write $B_j(\alpha)$ for failure in this menu, with $h,\beta$ understood.
It does not assert that the full relation $W_j(C)$ has no offset-one
member.

For a source mass $\mu$, compute the shortest rank-preserving distance
$h_\mu(\eta)$ to each plateau state $\eta$. The minimum strict-exit length
to a specified target $\nu$ is the least $h_\mu(\eta)+1$ over reachable
$\eta$ with $d_*\eta=\nu$ and a strict rank drop. For each of the 67
positive witnesses in the companion table, both displayed corridor
lengths attain this minimum for their own endpoints. Word replay supplies
the marked packet, the landing offset, and the budget check.

### Lemma 7.1 (transposition landing)

The five-cell elimination yields

$$
\begin{aligned}
 B_2(132)&\iff h=3\land\beta=I,
 &B_3(132)&\iff\bot,\\
 B_1(213)&\iff\bot,
 &B_2(213)&\iff h=3\lor(h=4\land\beta=I),\\
 B_1(321)&\iff\bot,
 &B_3(321)&\iff h=3\land\beta=I.
\end{aligned}
 \tag{7.2}
$$

Thus every transposition has at least one good moved direction:

$$
 \alpha\text{ a transposition}
 \Longrightarrow
 \exists j\in\operatorname{Mov}(\alpha):
 \operatorname{Land}_1(W_j)\ne\varnothing.
 \tag{7.3}
$$

Five transposition contexts have only one menu-good direction.

### Lemma 7.2 (three-cycle landing)

If $\alpha=231$, every moved direction has a direct offset-one constructor. The
same holds for $\alpha=312$ except at $(h,\beta,j)=(5,S,2)$, where the explicit
Orbit-Closure germ supplies the relation. Hence

$$
 \alpha\text{ a three-cycle}
 \Longrightarrow
 \forall j\in\{1,2,3\},
 \quad \operatorname{Land}_1(W_j)\ne\varnothing.
 \tag{7.4}
$$

The Orbit-Closure word closes the tagged packet's four-cycle before the final
strict fusion.

### Theorem 7.3 (Low-Transport Lemma)

Let $C$ be a non-predecessor extremal carrier context. If $\alpha$ is
nonidentity, then

$$
 \exists j\in\operatorname{Mov}(\alpha),
 \quad
 \exists B\in W_j(C):
 \operatorname{Land}(B)=1.
 \tag{7.5}
$$

**Proof.** Every nonidentity element of $S_3$ is a transposition or a
three-cycle. Apply Lemma 7.1 or Lemma 7.2. $\square$

## 8. The Identity Boundary and Credit Reallocation

When $\alpha=e$, the moved-slot menu is empty. The ambient 36-cell table has
six such cells: five belong to $\mathcal C_{\rm sel}^{(7)}$, while the
predecessor cell belongs to $\mathcal C_{\rm pred}^{(7)}$.

| $h$ | $\beta$ | $\pi$ | selected outcome or boundary status |
| ---: | --- | --- | --- |
| 3 | $I$ | $e$ | adjacent boundary: predecessor section exception |
| 3 | `S` | `(4 5)` | offset-one heavy comb |
| 4 | `I` | `(3 4)` | offset-two heavy-comb bridge |
| 4 | `S` | `(3 5 4)` | offset-one heavy comb |
| 5 | `I` | `(3 4 5)` | offset-one heavy comb |
| 5 | `S` | `(3 5)` | rank-two `(5,2)` fallback |

The predecessor cell is outside the selected carrier and uses the independent
$p^6d$ section. The $(3\ 4)$ cell
uses an explicit $p^3dp^2d$ bridge. The $(3\ 5)$ cell uses the rank-two $(5,2)$
fallback.

For the source partition `(2,2,2,1)`,

$$
 \tau(2,2,2,1)=9,
 \qquad
 \tau(7)=36.
$$

Thus the total maturity credit is 27. The heavy-comb and fallback channels
allocate it as

$$
 20+B_2(6,1)=20+7=27,
 \qquad
 12+B_2(5,2)=12+15=27.
 \tag{8.1}
$$

The `(5,2)` fallback does not create credit. It spends eight fewer units in
the rank-four prefix and leaves eight additional units for the rank-two tail.

### Theorem 8.1 (extremal carrier completion at n=7)

Every context in the 35-context selected carrier
$\mathcal C_{\rm sel}^{(7)}$ admits a local completion into the exact low-rank
base. Its 30 cells with $\alpha\ne e$ are covered by Theorem 7.3. Its five
non-predecessor cells with $\alpha=e$ are covered by three direct heavy-comb
channels, one bridge, and one $(5,2)$ fallback. Equation (8.1) closes the two
possible terminal credit allocations.

For the offset-one heavy combs the remaining $(6,1)$ state resets by
$p^6d$, using the seven units in (8.1). The adjacent predecessor cell is
handled by its own section, outside $\mathcal C_{\rm sel}^{(7)}$.

## 9. Sufficient Completion Interfaces

### 9.1. Checkpoints and local information

A section determines where descent begins. A completion relation describes
what can be done from the chosen checkpoint. The two roles are distinct:
activation is necessary for the $n=6$ section, but does not ensure that
every activated endpoint descends. At a fixed source, Theorem 4.3 shows
why one shortest word per mass endpoint is not sufficient for a
packet-addressed completion relation.

On the $n=7$ carrier a finite menu is sufficient when it represents at
least one admissible descending receipt. Distinct receipts may realize
the same role channel. This is a sufficiency statement about the
specified observable, not a minimum-size result.

### 9.2. Size of the shortest-exit representation

For a source mass with $r$ nonempty packets, let $m_s$ be the number of
packets of mass $s$. Rank-preserving steps keep these multiplicities. The
number of mass states on the plateau is therefore at most

$$
N_\mu=\frac{n!}{(n-r)!\prod_s m_s!}.
$$

Keep the labelled plateau edges increasing the distance from the source
by one. For each strict-exit target, attach the outgoing defect edges whose
prefix distance plus one is minimal for that target. A shortest strict exit
must use a shortest rank-preserving prefix to its pre-exit mass: replacing
a longer prefix with a shorter one preserves the final mass transition.
Conversely, the retained paths and exit edges attain the target's minimal
length. This gives a directed acyclic graph with at most $N_\mu$ plateau
vertices and $2N_\mu$ labelled edges, counting the exit edges. The longest
endpoint-shortest exit has length at most $N_\mu$. At fixed rank this is an
$O(n^r)$ representation of the word relation. It need not have polynomially
many paths, and the argument does not give the same bound after adding
constraints on packet ancestry or accounting. The number of role conditions
needed for descent at general $n$ is a separate question.

### 9.3. Same-witness typed bridge

On the 35 selected contexts at $n=7$, a packetwise atom bijection connects
the actual rank-four state to its canonical typed state. Together with the
rank-five-to-rank-four transfer and the rank-four return, it gives the
$30\to27\to0$ credit chain in the interface of Paper XXVIII [@paper28].
The same construction supplies a projectable origin on each of these
contexts.

A raw witness records the labelled source, its strict first-exit word and
its actual replay target. Membership in the typed relation adds role and
ancestry data; projectability requires authorization and `Proj_ISE` on
that same transfer. In common atom coordinates, the lift identifies the
sources and the actual targets:

$$
\operatorname{source}_{\mathrm{typed}}=\operatorname{source}_{\mathrm{raw}},
\qquad
\operatorname{actualTarget}_{\mathrm{typed}}=\operatorname{target}_{\mathrm{raw}}.
$$

It also preserves the defect and word. The source, actual target, and
canonical target must have section-rank labels equal to their mass ranks.
A packetwise handoff preserves the mass rank; transfer of this
well-typedness to the canonical target also requires preservation of
the section label.

Replay sends each source atom to its prescribed coordinate. It allows the
target distinguished packet to be selected by its target role. This is
distinct from requiring ancestry-continuous transport,

$$
\operatorname{distCoord}_{\mathrm{target}}
=w(\operatorname{distCoord}_{\mathrm{source}}).
$$

Raw origin supply together with a faithful projectable lift gives
Projectable-Origin Supply (POS) on the same witness. The construction
establishes this implication on the 35 selected contexts. The general
adapter alignment transports returns. Supplying raw origins at general
$n$ is a separate problem (Paper XXVIII, Open Problem 7.1, and Paper XXIX,
Section 7 [@paper28; @paper29]). The XXVIII contexts with kernels
$\{0,6\}$ or $\{0,2\}$ do not cover the canonical XXIX example at $n=7$,
whose kernel is $\{0,1\}$. Also, replacing a raw exit by a chosen
endpoint-shortest representative can change the fused packet
(Theorem 4.3). A restricted raw relation would suffice if it supplied an
origin with a faithful projectable lift for every inherited context.

## 10. Related Work

The full-cycle letter places these actions in the class of circular
automata, for which Dubuc proved the Černý bound [@dubuc1998]. Steinberg
treated prime-cycle one-cluster automata [@steinberg2011onecluster], and
Zhu's preprint treats the positive-level one-cluster case
[@zhu2026onecluster]. For the broader reset-bound context see
[@volkov2026results; @szykula2026open]. Here the question is how to select
and describe local descent certificates within a class whose numerical
reset bound is already known.

Permutation letters with a rank-$(n-1)$ merging letter also occur in work
on generating slowly synchronizing automata and on complete reachability
for almost-group automata [@catalanoJungers2018; @casasTorres2024]. Rystsov
studies the subclass generated by a simple idempotent and a regular
permutation group [@rystsov2025]. Synchronizing-group and
transformation-monoid methods provide a wider setting
[@araujoCameronSteinberg2017; @steinberg2008representation]. Complete
reachability asks for words with prescribed image subsets
[@bondarVolkov2016]; its decision and reaching bounds are studied in
[@ferensSzykula2026; @zhu2024don]. A prescribed mass endpoint in the present
paper also gives multiplicities, and the completion relation records the
source packets merged on the way to it.

Subset extension analyzes words increasing preimage size, including
quadratic examples for the shortest extension of a specified subset
[@kisielewiczSzykula2016]. Rodaro and Venturi instead ask when a reset
bound lifts from a quotient automaton [@rodaroVenturi2026]. Our quotient
acts on proof data for a fixed automaton: the question is whether an
observable of its fusion history factors through the mass endpoint.

## 11. Computational Artifacts

The [RIME Lite repository](https://github.com/dooven-prime/rime-lite)
provides the Lean companion, statement map, and replay instructions under
`experiments/paper27/`. The companion checks the entry classification, the
two-witness obstruction, and the finite closure and typed handoff. The full
fiber classification uses the finite and affine arguments of Section 4.
Strict-exit minimality for the positive Low-Transport words is checked by
the distance test of Section 7.

## 12. Conclusion

Choosing a descent checkpoint and recording its completions are different
tasks. The entry section solves the first at $n=6$. The tied-exit
classification shows why the second cannot in general use mass endpoints
alone, while the $n=7$ construction shows how a finite relation retaining
packet identity can support both descent and a typed handoff.
