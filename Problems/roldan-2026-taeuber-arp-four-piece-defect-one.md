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

## Gap

Theorem 3 excludes defect zero. Corollary 5.5 gives the even-side
obstruction to defect one, and Proposition 7.1 gives the four-piece
forms. Section 10, question (2), leaves the uniform exclusion of defect
one to be proved, including the remaining odd sides in each form.
[Theorem 3](https://arxiv.org/html/2612.12915v1#Thmmainthm3)
· [Corollary 5.5](https://arxiv.org/html/2612.12915v1#S5.Thmtheorem5)
· [Proposition 7.1](https://arxiv.org/html/2612.12915v1#S7.Thmtheorem1)
· [Section 10, question (2)](https://arxiv.org/html/2612.12915v1#S10.I2.i2)

## Route

The Lean model uses finite sets of elementary triangles in the same axial
lattice as the [three-piece theorem](roldan-2026-taeuber-arp-conjecture-63.md).
Pairwise disjointness is on cells. The closed realizations are convex and
may meet on their boundaries. Congruence uses the Euclidean squared-distance
form in axial coordinates, with all plane isometries allowed.

Even sides are excluded by divisibility of the total area by four. At
$n=1$, four nonempty pieces covering six cells include at least two
congruent unit triangles.

For odd $n\ge3$ and defect one, suppose every point of a full interior
lattice chord belongs to two distinct pieces. Normalize the chord to
$y=k$ with $0\le k<n$. The pieces on each side cover that side. A single
upper piece would have cap area $x^2-n^2$ with $x=2n-k$, excluded by the
residues of $2x^2$ modulo five. A single lower piece would have area at
least $3n^2$, above either allowed area. Thus two pieces lie on each side.
The upper pair needs total area at least $3n^2-1$, and the cap area
forces $k=0$.

The two nonempty, cell-disjoint convex pieces covering the closed upper
half are the regions cut out by a lattice line. A parallel cut gives
another forbidden upper cap. Up to reflection, a transverse cut is
$x=t$ with $-n<t<n$. For $t\le0$ the lower-$x$ piece is a parallelogram
of area $2n(n+t)$, but defect one excludes piece areas divisible by $n$.
For $t>0$ the upper-$x$ piece is a triangle of area $(n-t)^2\le n^2$,
but defect one requires every piece area to exceed $n^2$. The chord
contradiction uses the partition and area premises alone.

In the absence of a full chord, angle and incidence counts give two
junctions with one internal edge or three junctions with three internal
edges. These determine the normalized two-Y, Y-and-T, and pinwheel
regions. Their area and congruence relations contradict defect one.

## Falsifier

A partition at any positive integer side length into four nonempty,
pairwise Euclidean-noncongruent convex unions of whole triangular cells
whose largest and smallest cell counts differ by one would contradict
the theorem.

## Evidence

The declaration
`D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one`
quantifies over all positive integer sides and all four-piece partitions
satisfying these hypotheses. Its conclusion excludes the spread of one
elementary triangle. The classification of sides that attain defect two
is a separate question.
[Project issue #43989](https://github.com/the-omega-institute/trureturing/issues/43989)
· [Library citation](../Library/Convexity/roldan2026taeuberarp.md)
· [Lean declaration](../D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.lean)
· [Blueprint theorem](../Blueprint/D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.md)

## Triage

The theorem covers the defect-one clause of Section 10, question (2),
for every positive integer side and every admissible four-piece partition.

## ASSUMED-UNVERIFIED

The literature check covers the pinned v1 source and the bounded search
recorded in the project issue. Later versions, independent resolutions
outside that search, and publication priority remain unverified.
[Project issue #43989](https://github.com/the-omega-institute/trureturing/issues/43989)
