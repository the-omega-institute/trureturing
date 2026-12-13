---
slug: roldan-2026-taeuber-arp-four-piece-defect-one
bibkey: roldan2026taeuberarp
doi: null
url: https://arxiv.org/abs/2612.12915v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one
---

# Roldán's four-piece defect-one question

## Problem

Section 10, question (2), asks, “Do four pieces reach defect 2 only on this
family, and defect 1 never?” The defect-one clause asks whether every
partition of a regular lattice hexagon of positive integer side length
into four nonempty, pairwise noncongruent convex polyiamonds has area spread
different from one. Area is measured in elementary lattice triangles.
[Section 10, question (2)](https://arxiv.org/html/2612.12915v1#S10.I2.i2)

## Motivation

The area total is $6n^2$. Even side lengths give an immediate obstruction
to a spread of one. At odd side lengths, spread one would force the
four areas to be $(3n^2-1)/2$ and $(3n^2+1)/2$, twice each. The structure
in Proposition 7.1 constrains which pieces could have those areas.
[Proposition 7.1](https://arxiv.org/html/2612.12915v1#S7.Thmtheorem1)

## Route

The Lean model uses finite sets of elementary triangles in the same axial
lattice as the [three-piece theorem](roldan-2026-taeuber-arp-conjecture-63.md).
Pairwise disjointness is on cells. The closed realizations are convex and
may meet on their boundaries. Congruence uses the Euclidean squared-distance
form in axial coordinates, with all plane isometries allowed.

For an odd side of length at least three, a full chord gives either a cap
excluded by an area congruence modulo five or two congruent parallelograms.
In the absence of a full chord, angle and incidence counts give two
junctions with one internal edge or three junctions with three internal
edges. These determine the normalized two-Y, Y-and-T, and pinwheel
regions. Their area and congruence relations contradict defect one.

## Evidence

The declaration
`D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one`
quantifies over all positive integer sides and all four-piece partitions
satisfying these hypotheses. Its conclusion excludes the spread of one
elementary triangle. The classification of sides that attain defect two
is a separate question.
[Project issue #43989](https://github.com/the-omega-institute/trureturing/issues/43989)
· [Library citation](../Library/Convexity/roldan2026taeuberarp.md)
