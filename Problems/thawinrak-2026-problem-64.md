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
singletons, so their trimmed simplices sum to the closed unit cube.

## Route

A finite object consists of a support of active principal labels, a bounded
Hall-feasible demand vector in the residual neighborhoods, an assignment of
the coordinate letters to blocks of prescribed sizes, a global permutation
preserving those labels, and cycle decorations. Each active principal block
has a two-cycle containing its least letter. The other principal cycles of
length $s$ choose exponents from $0$ through $s$. An auxiliary cycle of length
$s$ chooses one of the corresponding weight's colors and an exponent from
$1$ through $s$. Fixed points are separate cycles. The statistic adds the
chosen exponents and one for each active principal block.

The weighted and squarefree binomial counts both follow from the actual
lattice-point capacity problem. Rooted transportation trees supply the
squarefree Hall bijection. Polynomial regrouping and the cycle-index
identities identify the monomial enumerator with the factorial-scaled magic
polynomial. Evaluation on every nonnegative integral dilation establishes
the Ehrhart polynomial, and uniqueness of this polynomial and its magic
basis gives the coefficient identity.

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
