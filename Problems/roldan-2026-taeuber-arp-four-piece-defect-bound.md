---
slug: roldan-2026-taeuber-arp-four-piece-defect-bound
bibkey: roldan2026taeuberarp
doi: null
url: https://arxiv.org/abs/2612.12915v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one
---

# Roldán's four-piece chord-defect lower bound

## Problem

Section 10, question (2), asks, “Is there an analogue of Corollary 5.2
for four pieces?” Let $n\ge2$ be an integer and let $\Delta$ denote the
largest area minus the smallest in a partition of the regular side-$n$
lattice hexagon into four nonempty pairwise noncongruent convex polyiamonds.
Area counts elementary lattice triangles. The four-piece analogue proved
here is
$$
\Delta\ge\min\!\left(n,\left\lceil\frac{2\delta_4(n)}3\right\rceil\right),
\qquad
\delta_4(n)=\min_{x\in\mathbb Z,\ n<x<2n}|2x^2-5n^2|.
$$
[Section 10, question (2)](https://arxiv.org/html/2612.12915v1#S10.I2.i2)

## Motivation

Corollary 5.2 uses chord areas to bound the three-piece defect. In the
four-piece case an off-center cap has area $x^2-n^2$, and twice its
deviation from the mean $3n^2/2$ gives the discrepancy in the minimum.
The defect-one theorem established the interface geometry used to
classify the four-piece configurations.
[Corollary 5.2](https://arxiv.org/html/2612.12915v1#S5.Thmtheorem2)
· [Defect-one dossier](roldan-2026-taeuber-arp-four-piece-defect-one.md)

## Gap

Proposition 7.1 gives the possible four-piece cut configurations. The
lower bound requires a quantitative exclusion of the no-chord forms
when $\Delta<n$, and a proof that a full chord in this range leads to
an actual off-center cap among the four pieces.
[Proposition 7.1](https://arxiv.org/html/2612.12915v1#S7.Thmtheorem1)

## Route

The model represents each piece by its finite set of elementary triangles.
Disjointness is on cells, convexity is on the closed realizations, and
congruence uses the axial squared-distance form of Euclidean plane
isometries. The total area is $6n^2$. Summing the three differences
from an area $A_i$ gives $|4A_i-6n^2|\le3\Delta$, so $\Delta<n$ implies
$n^2<A_i<3n^2$ for every label.

Without a full chord, the two-Y, Y-and-T, and pinwheel cases each force
a gap of at least $n$ or congruent pieces. For a full chord, normalize its
level to $0\le k<n$. A lone lower piece is too large. A lone upper
piece is already an off-center cap. In a two-plus-two split the upper
area is at least $3n^2-\Delta$, which forces a central chord. Two transverse
half-cuts would leave either a piece of area at most $n^2$ or congruent
parallelograms of equal area divisible by $2n$. A parallel half-cut gives
the required cap.

The cap is a labelled piece after a hexagon symmetry. With $x=2n-k$
for its strictly off-center level $k$, the area estimate gives
$2|2x^2-5n^2|\le3\Delta$. Taking the minimum proves the discrepancy
bound for $\Delta<n$. The side-length truncation covers $\Delta\ge n$.

## Falsifier

An admissible partition at an integer side $n\ge2$ with defect below
both $n$ and $\lceil 2\delta_4(n)/3\rceil$ would contradict the theorem.

## Evidence

The Lean declaration is `D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.four_piece_defect_lower_bound`.
It uses the integer quotient `(2 * delta4 n hn + 2) / 3` for the ceiling.
The cap theorem identifies the closed region of an original labelled piece
in a symmetry of the partition.
[Project issue #44010](https://github.com/the-omega-institute/trureturing/issues/44010)
· [Lean declaration](../D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.lean)
· [Blueprint theorem](../Blueprint/D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.md)

## Triage

The bound applies to every admissible four-piece partition of integer side
$n\ge2$. Attainment of the bound and the characterization of sides with
defect two are separate questions.

## ASSUMED-UNVERIFIED

The source locator refers to the pinned arXiv v1. Publication priority
and later versions remain unverified.
[Library citation](../Library/Convexity/roldan2026taeuberarp.md)
