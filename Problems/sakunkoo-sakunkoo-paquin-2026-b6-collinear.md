---
slug: sakunkoo-sakunkoo-paquin-2026-b6-collinear
bibkey: sakunkoosakunkoopaquin2026collinear
doi: 10.48550/arXiv.2608.00889
url: https://arxiv.org/abs/2608.00889v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Lattices/B6CollinearClassification.b6_collinear_iff_unconditional
---

# Sakunkoo–Sakunkoo–Paquin’s six-boundary-point question

## Problem

Jonathan Sakunkoo, Annabella Sakunkoo and Dana Paquin ask in §6, printed
page 10, which integers are B6-collinear. Section 1 defines a positive integer
as B6-collinear when at least one lattice triangle realizes six boundary
lattice points and that interior count, and the interior lattice points of
every realizing triangle are collinear.
[Question](https://arxiv.org/html/2608.00889v1#S6.p3.1) ·
[Definition](https://arxiv.org/html/2608.00889v1#S1) ·
[Issue #38402](https://github.com/the-omega-institute/trureturing/issues/38402)

## Motivation

The source classifies the cases of four and five boundary points. The next
case requires determining which counts are feasible as well as which feasible
counts force collinearity.

## Gap

For every positive integer $k$, the classification is $k=1$ or $k=2$.
The feasibility criterion is $k \equiv 0 \pmod{2}$ or $k \equiv 1 \pmod{3}$.
Lean represents triangles by three points of $\mathbb{Z}^2$ with nonzero
difference determinant. The region is their real convex hull. Frontier and
interior counts take the cardinalities of the integer preimages, and the
universal clause uses real affine collinearity of the embedded interior
lattice points.

## Route

For consecutive edge vectors $u,v$, the product of their gcd contents divides
$|\det(u,v)|$. With six boundary points the edge contents are a permutation
of $(1,1,4)$, $(1,2,3)$ or $(2,2,2)$. Thus $4$ or $6$ divides twice the area
$D$, and the triangular Pick identity gives $D=2(k+2)$.

For even $k \ge 4$, write $h=(k+2)/2=2^s m$ with $m$ odd. Use the triangle
$(0,0),(4,0),(m+2,h)$. Its slanted edges are primitive because $m \pm 2$ are
coprime to both $2$ and $m$. For $k \ge 4$ with $k \equiv 1 \pmod{3}$, put
$h=(k+2)/3$ and use $(0,0),(3,0),(2,2h)$. The edge contents are $3,1,2$.
The determinants are $4h$ and $6h$ respectively. Strict horizontal slices
give two consecutive interior points on the row of height one and a third
on the row of height two, so the difference determinant is one.

The triangles $(0,0),(3,0),(2,2)$ and $(0,0),(4,0),(3,2)$ realize $k=1$ and
$k=2$. Every set of one or two points is collinear.

## Falsifier

A feasible count outside the two residue classes would refute the
feasibility criterion. A realizing triangle with noncollinear interior
points at $k=1$ or $k=2$, or a larger feasible count with universal
collinearity, would refute the classification.

## Evidence

The determinant-to-barycentric bridge identifies the counted sets with the
Euclidean frontier and interior. The formal proof includes the triangular
Pick identity and the edge-content boundary formula.
[Blueprint](../Blueprint/D5/S3/Arith/Lattices/B6CollinearClassification.md) ·
[Source note](../Library/Convexity/sakunkoosakunkoopaquin2026collinear.md)

## Triage

Theorem for the $B(T)=6$ question in §6. The subsequent questions for
arbitrary boundary counts and for polygons remain outside the scope.

## ASSUMED-UNVERIFIED

Literature priority beyond the searches recorded in issue #38402 remains
unverified.
