---
slug: thawinrak-2026-problem-64
bibkey: thawinrak2026preorderfilter
doi: 10.48550/arXiv.2612.13314
url: https://arxiv.org/abs/2612.13314v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.problem64_source_instances
---

# A combinatorial interpretation of the magic coefficients

## Problem

Problem 6.4 asks for a direct, natural combinatorial interpretation of the
nonnegative integers $n!c_i$ in the magic expansion of the preorder polytope,
and for its extension to preorder-filter polytopes and cube-augmented
polytopes.
[Problem 6.4](https://arxiv.org/html/2612.13314v1#S6.Thmlemma4) · [Preregistration #42212](https://github.com/the-omega-institute/trureturing/issues/42212)

## Motivation

All three families have the same diagonal-neighborhood structure. A principal
summand has unit weight. The optional auxiliary summands have nonnegative
integral weights. In the cube-augmented case the principal neighborhoods are
singletons. Their trimmed simplices sum to the closed unit cube, which is
added to the weighted Minkowski sum of the auxiliary trimmed simplices.

## Gap

The source establishes nonnegativity for the three families. Problem 6.4
asks for finite objects whose statistic fibers give the factorial-scaled
coefficients, including the contributions from weighted auxiliary filters
and the cube-augmented sums.

## Route

Choose the support $H$ of active principal labels and a bounded demand on
each active principal or auxiliary label. The active principal demands are
positive. For every subset $J$ of these labels, the residual Hall inequality
is $\sum_{j\in J} d_j\le |(\bigcup_{j\in J} N_j)\setminus H|$, where $N_j$
is the coordinate neighborhood of label $j$. Assign the letters to blocks,
using one more than the demand for each active principal block and exactly
the demand for each auxiliary block. Put the remaining letters in an unused
block. A single permutation preserves the blocks.

The least letter in each active principal block must lie in a two-cycle.
The permutation determines its partner, and the two-cycle contributes one.
Each other cycle of length $s$ in that block independently chooses an
exponent from $0$ through $s$. Each auxiliary cycle of length $s$
independently chooses one of the $v_j$ colors of its label and an exponent
from $1$ through $s$. Each fixed point counts as its own cycle of length one.
Unused letters may permute freely within their block. Their cycles have no
decoration choices and contribute zero. The statistic adds the chosen
exponents and the distinguished two-cycle contributions.

The weighted and squarefree binomial counts both follow from the actual
lattice-point capacity problem. Rooted transportation trees supply the
squarefree Hall bijection. Polynomial regrouping and the cycle-index
identities identify the monomial enumerator with the factorial-scaled magic
polynomial. Evaluation on every nonnegative integral dilation establishes
the Ehrhart polynomial, and uniqueness of this polynomial and its magic
basis gives the coefficient identity.

### The empty-support term of Equation (50)

Sum over every $H$, including $H=\varnothing$, and omit the separate
constant $1$. The all-zero demand at empty support contributes $1$, and
the feasible nonzero auxiliary demands contribute there as well. This is
the grouping in `rawMagic_eq_grouped` and agrees with Equations (45) and
(46).
[Eq. (45)](https://arxiv.org/html/2612.13314v1#S5.E45) · [Eq. (46)](https://arxiv.org/html/2612.13314v1#S5.E46) · [Eq. (50)](https://arxiv.org/html/2612.13314v1#S5.E50) · [Lean regrouping](../D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/PolynomialRegrouping.lean)

For one reflexive coordinate and its singleton auxiliary filter of weight
$v>0$, the interval sum is $Q=[0,1]+[0,v]=[0,1+v]$. Its $t$-dilate has
$1+(1+v)t=(1+t)+vt$ integer points, so the magic polynomial is $1+vw$.
The only nonempty $H$ deletes the sole coordinate, which makes a positive
principal demand infeasible. The printed Eq. (50) therefore gives $1$.
At $H=\varnothing$, the sole letter is either an unused fixed point,
contributing $1$, or an auxiliary fixed point with exponent one and one
of $v$ colors, contributing $vw$ in total. Here $1!=1$, so the decoration
enumerator is the magic polynomial itself.

## Falsifier

An instance violating the equality of the statistic fiber cardinality
and the scaled magic coefficient in any of the three families, including
zero weights or empty dimensions, would contradict the claimed formula.

## Evidence

The single conjunctive theorem covers the principal-filter sums of every
finite preorder on the coordinates, its sums with all nonempty filters
and arbitrary nonnegative integral weights, and the cube-augmented sums
with arbitrary finite left label sets and neighborhoods. It provides
existence of the counting polynomial and its normalized magic expansion
and the cardinality formula for every such expansion and every index.
[Lean source](../D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.lean) · [Scribe source](../Blueprint/D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.scribe.cs) · [Literature note](../Library/Convexity/thawinrak2026preorderfilter.md)

## Triage

Tier 1 external named open problem with admission basis
`open-problem-resolution`.

## ASSUMED-UNVERIFIED

The literature search covers the sources listed in the preregistration.
Priority outside those sources remains unverified.
