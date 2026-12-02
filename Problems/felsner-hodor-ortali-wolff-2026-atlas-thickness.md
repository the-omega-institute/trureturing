---
slug: felsner-hodor-ortali-wolff-2026-atlas-thickness
bibkey: felsner2026navigating
doi: 10.48550/arXiv.2605.20877
url: https://arxiv.org/html/2605.20877v3#S6.I1.i2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SweepDimension/FiniteDilworth
---

# Dimension three and unbounded atlas thickness

## Problem

Felsner, Hodor, Ortali and Wolff ask in §6 item 2 whether order dimension and
atlas thickness are functionally equivalent. Their Theorem 1 proves
$\dim(P)\le 2\operatorname{at}(P)$. The remaining direction asks whether
there exists a function $F\colon\mathbb N\to\mathbb N$ such that
$\operatorname{at}(P)\le F(\dim(P))$ for every finite poset $P$.
[Version 3, §6 item 2](https://arxiv.org/html/2605.20877v3#S6.I1.i2) ·
[Theorem 1](https://arxiv.org/html/2605.20877v3#Thmtheorem1)

In the main definition a chart is an injection $\mu\colon P\to\mathbb R^2$.
An element $x$ is tight if, for every $y\in P$,
$$
x\le_P y \quad\Longleftrightarrow\quad
\mu_1(x)\le\mu_1(y)\ \text{and}\ \mu_2(x)\le\mu_2(y).
$$
An atlas is a family of charts in which each $x$ is tight on at least one
chart. Its minimum size is $\operatorname{at}(P)$.
[Definitions](https://arxiv.org/html/2605.20877v3#S1)

## Motivation

The finite chain-cover theorem used in the paper bounds atlas thickness
in terms of width. Whether order dimension alone controls the number of
charts is a separate question. A counterexample family must grow atlas
thickness with dimension held fixed.
[Proof of Theorem 1](https://arxiv.org/html/2605.20877v3#Thmtheorem15) ·
[Finite chain-cover source](../D5/S3/Combinatorics/SweepDimension/FiniteDilworth.lean) ·
[Issue #36626](https://github.com/the-omega-institute/trureturing/issues/36626)

## Gap

Fishburn's 1990 result gives dimension-three posets of arbitrarily large
partition thickness. The tight elements of a chart induce an order of
dimension at most two, so assigning elements to witnessing charts gives a
partition of size at most the atlas size. This yields the qualitative
answer. The word construction below gives an explicit size and lower bound
at each word length. [Library note and Fishburn citation](../Library/FiniteGeometry/felsner2026navigating.md)

## Route

Let $S_3$ have lower letters $a_0,a_1,a_2$ and upper letters $b_0,b_1,b_2$.
Its strict relations are $a_i<b_j$ for $i\ne j$. Let $P_m$ be the length-$m$
words in these six letters, with $x<y$ precisely when the letter of $x$ at
the first differing position is below the letter of $y$ in $S_3$. Add
equality for the weak order. This is the $m$-fold lexicographic power of
$S_3$ and has $6^m$ elements. It contains $3^m$ words using only lower
letters.

For each $i\in\{0,1,2\}$, put $j=i+1$ and $h=i+2$ modulo three.
The total letter order
$$
a_j<a_h<b_i<a_i<b_j<b_h
$$
extends $S_3$. The order indexed by $i$ puts $b_i$ before $a_i$, and the
other two put $a_i$ first in this pair. For distinct indices $i,j$, the
orders indexed by $i$ and $j$ put the corresponding lower letters in
opposite orders, and do the same for the corresponding upper letters.
The three orders therefore intersect in $S_3$. Their lexicographic
extensions to words all inspect the same first differing position, so
their intersection is $P_m$. This also shows that the word relation is a
partial order.

For $m\ge1$ fix a suffix of length $m-1$. The six words obtained by varying
the first letter form an induced $S_3$. Each of its three incomparable
diagonal pairs $(a_i,b_i)$ requires an extension with $b_i<a_i$ on this
copy. One extension cannot reverse two diagonals, since the crossed
relations would then give $b_i<a_i<b_j<a_j<b_i$. Thus the dimension of
$P_m$ is exactly three.

For distinct elements, the paper's weak coordinatewise order gives the
strict part of the product order by requiring at least one coordinate to
be strict. Injectivity makes this automatic whenever both weak
inequalities hold. For explicit tie handling, replace the coordinates by
the ranks of the lexicographic keys $(\mu_1,\mu_2)$ and
$(\mu_2,\mu_1)$. A tied coordinate is then ordered in the same direction
as the unequal one. For distinct elements, the original weak dominance
holds exactly when both new ranks increase strictly.

If the abstract's wording is read as strict inequality on both original
coordinates, take the strict successor set and handle equality of
elements separately. For that convention rank by $(\mu_1,-\mu_2)$ and
$(\mu_2,-\mu_1)$. Two distinct elements tied in one original coordinate
then have opposite rank orders, preserving the strict-both relation on
distinct elements. Pairs with two unequal coordinates keep both primary
comparisons. These conversions preserve tightness and hence atlas size
between the two conventions.
[Abstract](https://arxiv.org/abs/2605.20877v3) ·
[Main definition](https://arxiv.org/html/2605.20877v3#S1)

## Falsifier

Fix a chart on $P_m$ and a lower-letter prefix $p$ of length less than
$m$. Suppose every child prefix $p a_i$ has a tight lower word $u_i$
extending it. For each $i$, take $v_i=p b_i s$, where $s$ is any fixed
suffix of the remaining length. The first difference after $p$ gives
$u_i<v_j$ for $i\ne j$ and $u_i\parallel v_i$. Thus each coordinate
satisfies $\mu_r(u_i)\le\mu_r(v_j)$ for $i\ne j$, and for every diagonal
there is a coordinate $r$ with $\mu_r(v_i)<\mu_r(u_i)$. Two diagonals
would have to use the same coordinate among the two available. For
those indices $i,j$, the comparisons on that coordinate give
$$
\mu_r(v_i)<\mu_r(u_i)\le\mu_r(v_j)
  <\mu_r(u_j)\le\mu_r(v_i),
$$
a contradiction. The crossed inequalities allow ties. Under the
strict-both convention directly, the crossed inequalities are strict
and the diagonal inequalities weak, so the same cycle contradicts the
order on $\mathbb R$.

The prefixes of tight lower words form a tree in which each prefix has
at most two children. The empty prefix accounts for at most one node at
depth zero, and each subsequent level has at most twice as many nodes.
Thus one chart has at most $2^m$ tight lower words. Covering all $3^m$
lower words with $k$ charts forces
$$
3^m\le k\,2^m,\qquad
\operatorname{at}(P_m)\ge \left\lceil (3/2)^m\right\rceil.
$$
If $F$ existed, then $F(3)\ge(3/2)^m$ for every $m\ge1$. The latter
exceeds any fixed $F(3)$, for example by the lower bound $1+m/2$
from Bernoulli's inequality. This refutes a bound by dimension alone.

## Evidence

To see that an atlas always exists on a nonempty finite poset, use one
chart for each $x$. Put $\mu(x)=(0,0)$, place its strict successors at
distinct points in the positive quadrant, and place the other elements
at distinct points with both coordinates negative. The single-letter
obstruction is the one in Lemma 3.16.
The companion draft source path is
`D5/S3/Combinatorics/Poset/AtlasThickness`.
[Lemma 3.16](https://arxiv.org/html/2605.20877v3#Thmtheorem16)

## Triage

Theorem. For every $m\ge1$, the same $6^m$-element word poset has
dimension three and needs at least $\lceil(3/2)^m\rceil$ plane charts.

## ASSUMED-UNVERIFIED

Fishburn's abstract verifies the qualitative precursor. The full text
was unavailable through the publisher, so its witness construction
and the priority of the explicit quantitative bound remain unverified.
Formal verification of the companion draft is outside this dossier's scope.
