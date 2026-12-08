---
slug: alsinai-ahmed-tadpole-lower-detour-number
bibkey: alsinai2026detour
doi: 10.48550/arXiv.2611.26653
url: https://arxiv.org/abs/2611.26653v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.feasible_progression
---

# The Lower Detour Different-Distance Number of Tadpoles

## Problem

Ammar Alsinai and Hanan Ahmed ask in Problem 4.3 on page 13 of
*Detour different-distance sets in graphs*.

> Determine $\mathrm{dd}_D$ for lollipops, barbells and tadpoles, and both
> numbers for grids, sunlets, snakes and generalized Petersen graphs.

For integers $m\ge3$ and $n\ge1$, let $T(m,n)$ be the cycle $C_m$ on
$c_0,\ldots,c_{m-1}$ with the $n$-edge path $c_0,t_1,\ldots,t_n$ attached
at $c_0$. The vertex $t_i$ is at height $i$. The detour distance $D_G(u,v)$
is the length in edges of a longest simple path between the endpoints,
with $D_G(u,u)=0$. By Definition 1.1 a detour different-distance set
(DDD set) is a nonempty proper vertex set $S$ such that each vertex
outside $S$ has pairwise distinct detour distances to the members of $S$.
The lower number $\mathrm{dd}_D$ is the minimum cardinality of a DDD set
maximal under inclusion. [Author paper, §1 and Problem 4.3](https://arxiv.org/pdf/2611.26653v1) ·
[Source record and verified locator](https://github.com/the-omega-institute/trureturing/blob/dev/Library/FiniteGeometry/alsinai2026detour.md)

## Motivation

Adding a vertex may create ties whose observers are themselves included
in a larger DDD superset. Maximality therefore requires ruling out
every strict DDD superset. The lollipop progression lemma
`AlsinaiAhmed.Lollipop.feasible_progression`
supplies the equal odd gaps used to classify midpoint-closed selections.
[Author paper, pp. 1–2](https://arxiv.org/pdf/2611.26653v1#page=1)

## Gap

The tadpole clause of Problem 4.3 asks for the lower number for every
$m\ge3$ and $n\ge1$. A formula must give the order of an attaining
maximal DDD set and a lower bound for every maximal DDD set.
[Issue #41501](https://github.com/the-omega-institute/trureturing/issues/41501)

## Route

### Detour distance and closure under ties

Write $D(x,u)=D_G(c_x,c_u)$ and $D_u=D(0,u)$. For distinct cycle labels
let $\delta=|x-u|$. Then
$$
D(x,x)=0,\qquad D(x,u)=m-\min(\delta,m-\delta)\quad(x\ne u),
\qquad D_G(t_i,t_j)=|i-j|,\qquad D_G(c_u,t_i)=D_u+i.
$$
The two parts meet only at $c_0$. A simple path with both endpoints in
one part stays there, since an excursion through the other part would
revisit $c_0$. The longer cycle arc or the unique tail segment attains
the corresponding bound. A mixed path splits at $c_0$, and an attaining
cycle arc and tail segment concatenate to a simple path.

A nonempty proper set is DDD exactly when it contains every observer
tying two distinct selected vertices. Write $C$ for the selected cycle
labels and $A$ for the selected positive tail heights. The canonical
characterization `AlsinaiAhmed.Tadpole.isDDD_iff_observerConditions`
expresses this closure by the following tests.

| Selected pair | Cycle observer $c_x$ | Tail observer $t_j$ |
| --- | --- | --- |
| $c_u,c_v$ | A tie forces $x\in C$ when $2x\equiv u+v\pmod m$. | Equal depths $D_u=D_v$ force every tail vertex. |
| $t_i,t_k$ | The distances $D_x+i$ and $D_x+k$ distinguish the pair. | A tie forces $j\in A$ when $2j=i+k$. |
| $c_u,t_i$ | A tie forces $x\in C$ when $D(x,u)=D_x+i$. | A tie forces $j\in A$ when $i=D_u+2j$. |

### Midpoint structure and admissible cycle parts

An even gap between consecutive selections has an unselected integral
midpoint, so consecutive gaps are odd. In a triple of consecutive
selections, the two odd gaps make the midpoint of the outer two integral.
It must be the middle selection, so the gaps are equal. On the cycle the
same argument applies along oriented arcs, including across the
wraparound. With two cycle selections, both gaps must be odd. With at
least three, the common odd gap $q$ divides $m$, giving a residue class
modulo $q$.

The full cycle forces the full tail since $D_1=D_{m-1}$, contradicting
properness. A residue class through $0$ with $q>1$ and $m/q\ge3$ likewise
forces the full tail since $D_q=D_{m-q}$. Then $c_{(q+1)/2}$ lies outside
the class and ties $c_q$ and $t_1$.

The resulting nonempty admissible cycle parts are

- Every singleton $\{u\}$, including $\{0\}$.
- Every opposite-parity pair when $m$ is even.
- For each odd divisor $q>1$ of $m$ with $m/q\ge3$, every class
  $\{r,r+q,\ldots,r+(m/q-1)q\}$ with $1\le r<q$.

Each listed part is closed under cycle midpoints. For a residue class,
reduce $2x\equiv u+v\pmod m$ modulo the odd divisor $q$. The listed parts
also have distinct attachment depths among distinct members. Equal
depths would make $0$ a cycle midpoint, which is impossible for an
opposite-parity pair or a nonzero residue class.
`AlsinaiAhmed.Tadpole.IsDDD.admissibleCyclePart` classifies the nonempty
cycle parts of DDD sets.

### First failure and the longest passing tail prefix

Let $\Lambda=\Lambda(m,n)$ be the set of indices $\lambda=(C,a,s)$ for
the listed cycle parts. For each $C$ include $(C,0,1)$ for the empty tail
and every index with $1\le a\le n$ and $1\le s\le n$ odd. By the same gap
argument, a nonempty midpoint-closed tail is an arithmetic progression
with odd step, taking step $1$ for a singleton. Conversely, any prefix
of an odd-step progression contains all its integral midpoints.

For $a>0$ let $P_\lambda(i)$ be the indicator that both conditions hold.

1. $D(x,u)\ne D_x+i$ for every $u\in C$ and every cycle label $x\notin C$.
2. For every $u\in C$ with $i>D_u$ and $i\equiv D_u\pmod 2$, require
   $i\ge D_u+2a$ and $2s\mid i-D_u-2a$.

The first test rules out mixed ties at outside cycle observers. The
second places the forced tail observer at height $j=(i-D_u)/2$ in the
progression. Since $1\le j<i$, it must occur earlier in the prefix.
There are $N=1+\lfloor(n-a)/s\rfloor$ progression terms in range.
The candidate length is $L_\lambda=0$ for $a=0$. For $a>0$ it is
$$
L_\lambda=\sum_{j=0}^{\lfloor(n-a)/s\rfloor}
                  \prod_{k=0}^{j}P_\lambda(a+ks).
$$
A product contributes one exactly when every term through index $j$
passes. The first failure makes that and all later products zero.
`AlsinaiAhmed.Tadpole.TailPrefix.longestPrefix_eq_sum_prod` equates the
displayed sum in `candidateLength` with `longestPrefix`, using
`D = cycleDistance`, `R = cycleDepth`, and `heightBound n a s` equal
to $N$. The proofs of candidate soundness and coverage use this equality
to apply the first-failure characterization. By
`AlsinaiAhmed.Tadpole.TailPrefix.longestPrefix_spec`, the length is the
first failing index, or $N$ when every term passes.

Write $C_\lambda=C$ and define the tail
heights and weight by
$$
A_\lambda=\{a+js:0\le j<L_\lambda\},
\qquad w_\lambda=|C_\lambda|+L_\lambda.
$$
Every indexed candidate is DDD. Its cycle part is nonempty and omits a
cycle vertex, and the midpoint and mixed tests enforce closure.
Every DDD set with a nonempty cycle part is contained in the candidate
with the same cycle part and tail parameters. A tail-only DDD set is
contained in the full attached path including $c_0$, the candidate
$(\{0\},1,1)$. These are the soundness and coverage established by
`AlsinaiAhmed.Tadpole.candidate_isDDD` and
`AlsinaiAhmed.Tadpole.exists_candidate_superset`.

The attached path is itself a maximal DDD set of order $n+1$. By the
cycle classification a strict DDD extension could only add one odd
cycle label $u$ on an even cycle. If the shorter arc from $0$ to $u$ has
length $r\ge3$, its vertex at position $(r+1)/2$ ties $c_u$ and $t_1$.
For $r=1$, the vertex two steps from $0$ in the direction through $u$
gives the tie. Both observers lie outside the proposed extension.
This maximality is `AlsinaiAhmed.Tadpole.attachedPath_maximal`.

### Strict inclusion and maximal orders

For a nonempty prefix $\lambda=(C,a,s)$ write
$b_\lambda=a+s(L_\lambda-1)$ for its last height. For $\mu=(C',a',s')$,
tail inclusion $A_\lambda\subseteq A_\mu$ holds automatically when
$L_\lambda=0$. Otherwise it holds exactly when
$$
L_\mu>0,\qquad a'\le a,\qquad b_\lambda\le b_\mu,\qquad
s'\mid(a-a'),\qquad L_\lambda=1\ \text{or}\ s'\mid s.
$$
The endpoints give the bounds, the first height gives the congruence
of the starts, and the first two heights give the step divisibility
when both exist. Conversely, the bounds and divisibility place every
height in the containing prefix. Candidate inclusion also requires
$C_\lambda\subseteq C_\mu$. With both inclusions, strictness is
equivalent to $w_\lambda<w_\mu$.

Write $[Q]$ for the indicator of $Q$ and define
$$
E_\lambda=\sum_{\mu\in\Lambda}
 [w_\lambda<w_\mu]\,[C_\lambda\subseteq C_\mu]\,
 [A_\lambda\subseteq A_\mu].
$$
This counts indices of strict candidate supersets, as established by
`AlsinaiAhmed.Tadpole.extensionCount_eq_arithmetic_sum`. A candidate
with $E_\lambda=0$ is maximal among all DDD sets, since any strict DDD
superset would itself be contained in a strict candidate superset.
Conversely, a maximal DDD set equals any candidate containing it and
has no strict candidate superset. This correspondence gives the
equality of order sets in
`AlsinaiAhmed.Tadpole.maximalOrders_eq_candidateOrders`.

### The two formulas

For every $m\ge3$ and $n\ge1$ the lower number is the constrained minimum
$$
\boxed{\displaystyle
\mathrm{dd}_D(T(m,n))
=\min_{\substack{\lambda\in\Lambda\\E_\lambda=0}} w_\lambda.
}
$$
The full attached path ensures that the minimum is attained and lies
between $1$ and $n+1$. With the zero indicator
$Z(b)=\lfloor1/(1+b)\rfloor$ for $b\in\mathbb{N}$, the same number is
$$
\boxed{\displaystyle
\mathrm{dd}_D(T(m,n))
=1+\sum_{k=1}^{n} Z\!\left(
  \sum_{\lambda\in\Lambda}[w_\lambda\le k]\,Z(E_\lambda)
 \right).
}
$$
The inner sum is positive exactly when some maximal candidate has
weight at most $k$, even if several indices represent the same set.
The outer sum counts the positive $k$ below the minimum, all within
$1,\ldots,n$ by the bound $n+1$.

## Falsifier

A simple path longer than its stated bound or a bound with no attaining
path would refute the distance formula. A DDD set contained in no
indexed candidate, a candidate with $E_\lambda=0$ and a strict DDD
superset, or a disagreement between the two formulas would refute
the corresponding arithmetic claim.

## Evidence

The canonical Lean statements in
`D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber` each apply to every
$m\ge3$ and $n\ge1$.

- `AlsinaiAhmed.Tadpole.isLeast_maximalOrders_lowerNumber` proves that
  the lower number is attained and bounds the order of every
  inclusion-maximal DDD set from below.
- `AlsinaiAhmed.Tadpole.lowerNumber_eq_min` identifies the lower number
  with the minimum weight over the indices having $E_\lambda=0$.
- `AlsinaiAhmed.Tadpole.lowerNumber_eq_indicatorSum` identifies the lower
  number with the finite sum of zero indicators.

A transient exhaustive check for $T(9,5)$ gives the candidate $(\{3\},4,1)$
with vertex set $\{c_3,t_4,t_5\}$, weight three, and $E_\lambda=0$.
Every candidate of weight one or two has a strict candidate extension.
Both formulas give $\mathrm{dd}_D(T(9,5))=3$, in agreement with enumeration
of the native simple paths and maximal DDD sets.

## Triage

`theorem`

## ASSUMED-UNVERIFIED

Literature priority beyond the existing source and issue records
remains unverified. [Issue #41501](https://github.com/the-omega-institute/trureturing/issues/41501)
