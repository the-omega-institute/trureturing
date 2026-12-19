---
slug: marchwicki-2026-question-4-8-fixed-set
bibkey: marchwicki2026centrecantorval
doi: null
url: https://arxiv.org/abs/2612.25562v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/MarchwickiPeriodicThree.result
---

# The fixed-set clause of Marchwicki's Question 4.8

## Problem

For a given central Cantor set $C$, describe all positive integers $p$ for
which $p/2\in\operatorname{int}(pC)$, where $pC$ is the $p$-fold Minkowski
sum of $C$. Section 1.3 represents $C$ as the achievement set of a
positive strictly fast-convergent series of total one.
[Question 4.8, third clause](https://arxiv.org/html/2612.25562v1#S4.Thmtheorem8) · [Section 1.3](https://arxiv.org/html/2612.25562v1#S1.SSx3)

## Motivation

Remark 4.4(1) gives persistence along each parity class. The first two
clauses of Question 4.8 examine examples where success for an odd power
does not force success for the next even power. The third clause asks for
a criterion for each power of a fixed set.
[Previous multigeometric result](marchwicki-2026-question-4-8-multigeometric.md)

## Gap

Let $a\colon\mathbb N\to\mathbb R$ be nonnegative with $\sum_i a_i=1$,
and let $C$ consist of the sums of convergent subseries on arbitrary
subsets of the original indices. For $p\ge1$ and $n\ge0$, put

$$
S_{p,n}=\left\{\sum_{i<n} j_i a_i:0\le j_i\le p,\ j_i\in\mathbb N\right\},
\qquad R_n=1-\sum_{i<n}a_i,\qquad h=p/2.
$$

Call $u<v$ consecutive in $S_{p,n}$ when both belong to that set and
$S_{p,n}\cap(u,v)=\varnothing$. The distinct prefix values determine
consecutiveness even when several count prefixes have the same value.
Then

$$
pC=\bigcap_{n\ge0}\ \bigcup_{u\in S_{p,n}}[u,u+pR_n].
$$

For every $0<\delta\le h$,

$$
[h-\delta,h+\delta]\subseteq pC
\quad\Longleftrightarrow\quad
\forall n\ge0,\ \forall\text{ consecutive }u<v\in S_{p,n},\quad
(v-u>pR_n\ \land\ v>h)\Longrightarrow u+pR_n\ge h+\delta.
$$

Thus $h\in\operatorname{int}(pC)$ if and only if there exists
$0<\delta\le h$ satisfying the displayed test at every depth. The same
positive radius applies simultaneously at every depth.

## Route

Every element of the actual indexed sum is a sum with a count at
each index in $\{0,\ldots,p\}$. Any such count stream is also realizable
by $p$ subseries, by selecting a term in exactly the first $j_i$
subseries. Its weighted prefix of length $n$ differs from the full sum by
a value in $[0,pR_n]$. Conversely every prefix value is itself a genuine
sum, using zero counts beyond the prefix. The count-stream space is
compact and its series map is continuous by summable domination.
For a point in every cover, choose a prefix value within $pR_n$ of
the point at each depth. Since $R_n\to0$, compactness gives membership
in the actual sum.

Within the hull of a finite cover, its uncovered points lie precisely
in the open gaps $(u+pR_n,v)$ for consecutive values with $v-u>pR_n$.
For an uncovered point use the largest prefix at most the point and
the smallest prefix strictly above it. A gap meets the right half of the
centre interval exactly when $v>h$ and $u+pR_n<h+\delta$. These strict
inequalities account for touching endpoints. Complementary counts
$j_i\mapsto p-j_i$ reflect each cover in $p/2$, giving the condition on
both sides. At depth zero, $S_{p,0}=\{0\}$ and $R_0=1$, so the cover is
$[0,p]$ and the consecutive-gap condition is vacuous.

### Fixed-set interpretation

The successful positive powers are either empty or consist of two
nonempty parity tails with least even and odd successful powers $e$
and $o$. Adding one from $2C$ preserves a centre interval at power
$p+2$, as in Remark 4.4(1). If a power $p$ succeeds with radius $\delta$,
then multiplying every count by an even integer $m$ yields a centre
interval of radius $m\delta$ at the even power $mp$. Choose
$m\delta>1/2$. Adding zero from $C$ yields an interval of positive
radius $m\delta-1/2$ at the centre of the odd power $mp+1$. Both
parity minima therefore exist when the successful set is nonempty.
The exact prefix condition determines selection for the given sequence.

## Falsifier

A missing point in either inclusion of the actual-sum equality, a gap
test that depends on arbitrary duplicate prefix representations, a
failure at a touching endpoint, or a radius that is allowed to vary with
depth would invalidate the criterion.

## Evidence

The Lean module proves the intersection equality in
`minkowski_eq_iInter_prefixCover`, the finite gap equivalence in
`finite_gap_iff`, the fixed-radius equivalence in
`centre_interval_iff`, the interior characterization in
`centre_interior_iff`, and the two-parity-tail conclusion in
`centre_powers_empty_or_parity_tails`. The finite gap equivalence is
used directly in the fixed-radius proof. The centre theorems include all
nonnegative normalized sequences, hence the source representation with
strictly fast-convergent positive terms.
[Lean source](../D5/S3/Topology/Measures/MarchwickiCentrePrefix.lean) · [Issue #45360](https://github.com/the-omega-institute/trureturing/issues/45360)

## Triage

The characterization quantifies over all finite depths and gives both
directions for each positive power. A finite-state decision method for
integer-base multigeometric series is a separate question. Finite
termination for arbitrary real sequences is unestablished.

## ASSUMED-UNVERIFIED

Broader publication priority for the ordered-prefix criterion remains
unverified.
[Fixed source](https://arxiv.org/abs/2612.25562v1)
