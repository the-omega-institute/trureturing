---
slug: brenti-sentinelli-wachs-polytope-simplicity
bibkey: brentisentinelli2024wachs
doi: 10.1016/j.ejc.2023.103804
url: https://arxiv.org/abs/2212.04932v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/FaceFlags
---

# Ordinary Wachs polytope simplicity

## Problem

For every integer $m\ge 1$, form the points
$(\sigma(1),\ldots,\sigma(2m))\in\mathbb R^{2m}$ over bijections
$\sigma$ of $\{1,\ldots,2m\}$ such that
$|\sigma^{-1}(2j-1)-\sigma^{-1}(2j)|=1$ for each $1\le j\le m$.
Conjecture 6.3 asks whether their convex hull is simple. At every
vertex the number of incident one-dimensional faces must equal
the dimension of the affine span.
[Brenti–Sentinelli, arXiv:2212.04932v1, §6, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36)

## Motivation

The source gives the block bijection in Proposition 3.2 and reports
verification through $m=5$. It reports the odd hull $c(W(S_9))$
as nonsimple. The frozen FaceFlags module studies permutation flags in
the ordinary permutohedron, the mean factor in the even ordinary case.
[Proposition 3.2, p. 7](https://arxiv.org/pdf/2212.04932v1#page=7) ·
[Authors' verification, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36)

## Gap

The normal-fan theorem of Ardila–Castillo–Eur–Postnikov applies
to full regular Coxeter orbits. To apply it here one needs the
literal window coordinates to give the full ordinary orbit
times the cube, with the differences independent of the means.
[Proposition 6.2](https://arxiv.org/pdf/1904.11029v2#page=20) ·
[Corollary 6.3(2)](https://arxiv.org/pdf/1904.11029v2#page=21)

## Route

The inverse-position test gives a perfect matching of the position
path. Successively deleting its forced end edges leaves the blocks
$(2i-1,2i)$. Block means give all permutations of the distinct
weights $a_j=2j-\tfrac12$. Differences give all $m$ independent
signs. The pair mean and difference map is invertible and gives
the product of the mean-orbit hull and $[-1,1]^m$. At the increasing
mean vector the suffix deficits give nonnegative coefficients of
the adjacent-swap directions. With the cube directions, they give
exactly the incident axes.
[Common proof](../Library/PermutationPatterns/brentisentinelli2024wachs.md#blocks-and-the-full-convex-hull)

## Falsifier

A qualifying window whose pair coordinates lie outside the proposed
product, or a point of the proposed generating set with no inverse
window, would refute the product equality. A vertex of a qualifying
hull with a degree different from the affine dimension would refute
the conjecture.

## Evidence

The public proof on #37053 identifies both full generating sets.
At $m=3$ the ordinary integer-coordinate certificate checks 720
permutations and 48 qualifying windows with precisely 48 expected
images. The all-orders argument also gives equality of the full
convex hulls and the required vertex degrees. The combined Mathlib
stdin replay proves simplicity for the source-defined ordinary hull.
[Lean verification](../Library/PermutationPatterns/brentisentinelli2024wachs.md#lean-verification) ·
[Public proof on #37053](https://github.com/the-omega-institute/trureturing/issues/37053#issuecomment-7299207786)

## Triage

The conjecture holds for every $m\ge1$. The intrinsic dimension and
every vertex degree are $2m-1$. The hull has $m!2^m$
vertices and intrinsic normal fan $A_{m-1}\times A_1^m$.
[Common proof](../Library/PermutationPatterns/brentisentinelli2024wachs.md#blocks-and-the-full-convex-hull)

## ASSUMED-UNVERIFIED

The conjecture number is verified in arXiv v1. The journal text
was unavailable from the checked publisher and institutional
routes, leaving journal numbering and retention unverified.
The bounded literature search found no earlier ordinary Wachs
proof or refutation in all even sizes. First public Wachs-specific
solution priority remains unverified.
[Journal DOI](https://doi.org/10.1016/j.ejc.2023.103804) ·
[MathDB 381794](https://mathdb.com/p/381794)
