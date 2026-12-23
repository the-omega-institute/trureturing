---
slug: baril-ramirez-hexagonal-packing-schroder
bibkey: barilramirez2026hexagonalpacking
doi: 10.1016/j.disc.2026.115194
url: https://jl.baril.u-bourgogne.fr/hexagonal.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez
---

# A direct Schröder bijection for hexagonal circle-packing paths

## Problem

“We leave as an open question the task of finding a direct combinatorial
interpretation of this relation between the coefficients of A(1, y) and
the large Schröder numbers.” This follows Corollary 11 in both editions.
[Journal p. 16](https://jl.baril.u-bourgogne.fr/hexagonal.pdf#page=16) ·
[arXiv v1 p. 20](https://arxiv.org/pdf/2511.13446v1#page=20)

## Motivation

For each n ≥ 1, mark each nonempty quarter-plane walk along the six
left-to-right packing arcs from the origin back to the horizontal axis
with one of two labels. The walk has grade n when exactly n distinct
disks touch it from below under the slice and overlap convention of the
source note. The target is the disjoint union, over 0 ≤ i ≤ n, of ordered
pairs of native large Schröder paths with semilengths i and n − i.
There is no width cap on the packing walks.
[Preregistration #45931](https://github.com/the-omega-institute/trureturing/issues/45931)

An initial up-step and matching down-step around the first path, followed
by the second path, produce a Schröder path of semilength n + 1 with an
initial up-step. Removing the initial horizontal step from the other
class leaves a path of semilength n. With rₙ counting semilength n, this
gives the printed coefficient relation 2[yⁿ]A(1,y) = rₙ₊₁ − rₙ for n ≥ 1.

## Gap

The published question asks for an explicit invertible construction that
represents the geometric kissing statistic, including contacts confined
to tangency vertices. The BarilRamirez module gives the graded construction once the
geometric set equality identifies the eligible disks with the lower centres.
This uses the documented reading of “below.” The §3.9 registration remains unfinished.

## Route

At each L or R tangency vertex take its lower lattice centre. The real-plane
contact theorem identifies the image of the resulting finite set with
the disks below the six-arc graph that touch it. Deduplication is essential
even for a disk that owns no arc. Equations (7)–(8) parse the arc walk.
An external mark and the two kinds of later gaps encode the positive-grade
path as a four-coloured peakless Motzkin path, with the subpath in an arch
nonempty. A seven-case first-return decomposition is invertible and takes
this path to a pair of Schröder paths of the same total grade.

## Falsifier

A valid nonempty axis-to-axis walk with an eligible geometric contact
missing from its lower-centre set, a lower centre failing geometric contact,
an ambiguous first return, or either inverse failing at a positive grade.

## Evidence

- Six translated arcs and endpoint correspondence in `ArcWalk`.
- Lattice intersection and the continuous quarter-plane graph in
  `LatticeDisks` and `ArcGraph`.
- Real-plane set equality in `ContactGeometry.geometricContacts_eq_image`.
- Grade comparison and the bijection in `BarilRamirez.geometricPackingPathsEquiv`.

## Triage

The arc directions follow the drawings and equations (7)–(8). The source
note records the slice and overlap conventions used for “below.” The empty
packing walk contributes the constant term once. At grade zero the two-mark
nonempty packing carrier is empty and the native target contains the empty pair.
The preregistration records a bounded search of the related follow-up and
OEIS A239204.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded search in the preregistration is ASSUMED-UNVERIFIED.
