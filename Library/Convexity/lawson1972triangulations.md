---
bibkey: lawson1972triangulations
authors: Charles L. Lawson
year: 1972
title: Transforming triangulations
doi: 10.1016/0012-365X(72)90093-3
url: https://www.sciencedirect.com/science/article/pii/0012365X72900933
claim: Any two triangulations of a finite planar point set in general position are connected by diagonal exchanges.
strata_touched:
  - D5/S3/Geometry/PlanarTriangulation/Lawson
license: citation-only
triage: anchor
---

# Lawson's planar flip connectivity theorem

## Verified locator

Lawson, *Transforming triangulations*, Discrete Mathematics 3(4), 365–372.
The publisher record is https://www.sciencedirect.com/science/article/pii/0012365X72900933
(DOI 10.1016/0012-365X(72)90093-3). It identifies Lawson and the planar triangulation
transformations.
The Open Problems Project, Problem 28, under [Partial and Related Results](https://topp.openproblem.net/p28),
explicitly states planar flip connectivity. The
[fixed catalogue source](https://github.com/edemaine/topp/blob/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000028)
records the same statement and describes the move as a diagonal switch in a convex quadrilateral.

## Formal scope

A full triangulation covers the convex hull, uses all the vertices and has exact common-face
intersections. The Lean statement assumes at least three vertices and affine independence of
every triple. It includes existence and requires every stage of the connecting sequence to be
a full triangulation. A generic perturbation of squared heights accommodates cocircular points.
