---
slug: brenti-sentinelli-signed-wachs-polytope-simplicity
bibkey: brentisentinelli2024wachs
doi: 10.1016/j.ejc.2023.103804
url: https://arxiv.org/abs/2212.04932v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/FaceFlags
---

# Signed Wachs polytope simplicity

## Problem

For every integer $m\ge 1$, form the points
$(\sigma(1),\ldots,\sigma(2m))\in\mathbb R^{2m}$ over bijections
$\sigma$ of $\{\pm1,\ldots,\pm2m\}$ such that $\sigma(-i)=-\sigma(i)$
and $|\sigma^{-1}(2j-1)-\sigma^{-1}(2j)|=1$ for each $1\le j\le m$.
Conjecture 6.4 asks whether their convex hull is simple. At every
vertex the number of incident one-dimensional faces must equal
the dimension of the affine span. Distances in the test use the actual
signed integer positions.
[Brenti–Sentinelli, arXiv:2212.04932v1, §6, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36)

## Motivation

The source gives the signed block bijection in §4 and reports
verification through $m=3$. It reports the odd hull $c(W(B_3))$
as nonsimple. The frozen FaceFlags module gives context for the
ordinary permutohedron in the companion problem.
[Signed block bijection, §4, p. 19](https://arxiv.org/pdf/2212.04932v1#page=19) ·
[Authors' verification, p. 37](https://arxiv.org/pdf/2212.04932v1#page=37)

## Gap

The normal-fan theorem of Ardila–Castillo–Eur–Postnikov applies
to full regular Coxeter orbits. To apply it here one needs the
literal window coordinates to give the full signed orbit
times the cube, with the differences independent of the means.
[Proposition 6.2](https://arxiv.org/pdf/1904.11029v2#page=20) ·
[Corollary 6.3(2)](https://arxiv.org/pdf/1904.11029v2#page=21)

## Route

Every edge of the inverse-position matching lies on one signed
half-path because $-1$ and $1$ are at distance two. The matching
of the positive path consists of the forced blocks $(2i-1,2i)$, each containing
one absolute-value pair with common sign. Means give the full
signed orbit of $a_j=2j-\tfrac12$. Differences give all $m$
independent signs. The invertible pair map gives the product of
the signed-orbit hull and $[-1,1]^m$. The suffix deficit
coordinates give one axis for each adjacent swap and for the
flip of the smallest mean. The cube contributes $m$ more axes.
[Common proof](../Library/PermutationPatterns/brentisentinelli2024wachs.md#blocks-and-the-full-convex-hull)

## Falsifier

A qualifying window whose pair coordinates lie outside the proposed
product, or a point of the proposed generating set with no inverse
window, would refute the product equality. A vertex of a qualifying
hull with a degree different from the affine dimension would refute
the conjecture.

## Evidence

The public proof on #37053 identifies both full generating sets.
At $m=3$ the exact integer-coordinate enumeration checks 46,080
signed permutations and gives precisely the 384 expected images.
The all-orders argument also gives equality of the full convex hulls
and the required vertex degrees. The combined Mathlib stdin replay
proves simplicity for the source-defined signed hull.
[Lean verification](../Library/PermutationPatterns/brentisentinelli2024wachs.md#lean-verification) ·
[Public proof on #37053](https://github.com/the-omega-institute/trureturing/issues/37053#issuecomment-7299207786)

## Triage

The conjecture holds for every $m\ge1$. The intrinsic dimension and
every vertex degree are $2m$. The hull has $m!4^m$
vertices and intrinsic normal fan $B_m\times A_1^m$.
[Common proof](../Library/PermutationPatterns/brentisentinelli2024wachs.md#blocks-and-the-full-convex-hull)

## ASSUMED-UNVERIFIED

The conjecture number is verified in arXiv v1. The journal text
was unavailable from the checked publisher and institutional
routes, leaving journal numbering and retention unverified.
The bounded literature search found no earlier signed Wachs
proof or refutation in all even sizes. First public Wachs-specific
solution priority remains unverified.
[Journal DOI](https://doi.org/10.1016/j.ejc.2023.103804) ·
[MathDB 381795](https://mathdb.com/p/381795)
