---
slug: roldan-2026-taeuber-arp-four-piece-defect-two
bibkey: roldan2026taeuberarp
doi: null
url: https://arxiv.org/abs/2612.12915v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one
---

# Roldán's four-piece defect-two classification

## Problem

Section 10, question (2), asks, “Do four pieces reach defect 2 only on this
family?” For every integer side $n\ge2$, if the regular lattice hexagon
admits a defect-two partition into four pairwise noncongruent convex
polyiamonds, then $n=2m$ and $x^2-10m^2=1$ for positive integers $m,x$.
[Section 10, question (2)](https://arxiv.org/html/2612.12915v1#S10.I2.i2)

## Motivation

Corollary 5.5 constructs such a partition on each positive Pell side,
first at $n=12$. The necessity question asks whether there are any other
sides. [Corollary 5.5](https://arxiv.org/html/2612.12915v1#S5.Thmtheorem5)

## Gap

The cap discrepancy bound restricts a possible defect-two cap to four
discrepancies, only one of which directly gives the positive Pell
equation. The proof resolves the other discrepancies using the geometry of the
complement. At side two, where the defect equals the side length, the
proof excludes balanced covers directly.

## Route

Each label is a finite set of elementary triangles. The cell sets form a
partition, their closed realizations are convex, and congruence is tested
under all Euclidean isometries. If $n\ge3$, an actual cap after symmetry
has area $(2n-k)^2-n^2$ for $0<k<n$. Twice its deviation from the mean is
$d=2(2n-k)^2-5n^2$. The four-area spread bounds $|d|\le3$. Parity,
square residues and irrationality leave $d\in\{-3,-2,2,3\}$, and
$d=2$ implies the positive Pell equation.

The three pieces in the remaining closed lattice box have either the
two-chord form or the interior Y form. For $n\ge1425$ their area and
congruence conditions force the Pell equation. From side 3 through side
1424, the three residual deviations reduce by an integer square-root
bound to the cap pairs
$(5,2),(7,3),(31,13),(43,18),(74,31),(191,80),(265,111),(1177,493)$.
Exact cut checks and monotonicity handle the complements.

At side two the four cardinalities lie in $[5,7]$. Each convex candidate
is recovered by clipping the hexagon by its three integer axial
coordinate ranges. The finite check verifies the slab enumeration and
excludes pairwise noncongruent exact covers of the 24 cells.

For the converse, a positive Pell solution gives $4\mid n$ and
$n<x<2n$. The cuts $u=-(2n-x)$, $u=0$, and $v=-n/4$ in the half
$u\ge0$ yield areas $3n^2/2+1$, $3n^2/2-1$, $3n^2/2$, $3n^2/2$ in
the cap, strip, parallelogram and fourth region. Their squared
Euclidean diameters are $x^2$, $4n^2$, $37n^2/16$ and $25n^2/16$,
which are distinct by the Pell equation.

## Falsifier

A partition of the stated kind at any integer side $n\ge2$ outside the
positive Pell family would contradict necessity.

## Evidence

The Lean theorem is
`D5.S3.Geometry.Polygons.Roldan.FourPiece.Partitions.pell_of_defect_two`.
[Lean declaration](../D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity.lean)
· [Blueprint theorem](../Blueprint/D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity.md)
· [Project issue #44017](https://github.com/the-omega-institute/trureturing/issues/44017)
· [Lean equivalence](../D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.lean)
· [Blueprint equivalence](../Blueprint/D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.md)
· [Library citation](../Library/Convexity/roldan2026taeuberarp.md)

## Triage

The equivalence applies to every integer side $n\ge2$. Its sufficient
direction formalizes the construction in Corollary 5.5.

## ASSUMED-UNVERIFIED

The source locator refers to arXiv v1. Publication priority and later
versions remain unverified.
