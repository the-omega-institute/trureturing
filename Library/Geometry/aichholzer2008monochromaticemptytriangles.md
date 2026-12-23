---
bibkey: aichholzer2008monochromaticemptytriangles
authors: Oswin Aichholzer, Ruy Fabila-Monroy, David Flores-Peñaloza, Thomas Hackl, Clemens Huemer, Jorge Urrutia
year: 2008
title: Empty Monochromatic Triangles
doi: null
url: https://cccg.ca/proceedings/2008/paper18.pdf
claim: Every two-colored set of n points in the plane in general position has a constant times n to the five-fourths monochromatic empty triangles.
strata_touched:
  - D5/S3/Geometry/Convex/MonochromaticEmptyTriangles
license: citation-only
triage: anchor
---

# Monochromatic empty triangles

Theorem 4 of the 20th Canadian Conference on Computational Geometry paper
gives the five-fourths exponent. Lemma 1 relates containment over the three
sides of a triangle. Lemma 2 uses long chains to refine a triangulation.
Lemma 3 bounds the number of triangles lost to the opposite color.
The formalization proves the bound with constant 1/96 for at least 65536
points, under the paper's no-three-collinear hypothesis.

The Lean layer-counting proof adapts
[AlyciaBHZ's contribution](https://github.com/lean4human/L4H-20261222-080621-9C5D-MonochromaticEmptyTrianglesFiveFourthsBound/issues/2#issuecomment-7946312840)
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The hull
and counting code adapts four modules by chronoai-shining at
[revision 7b8ea0e374ef162b0c4e493da68cd4ce5a60ed9e](https://github.com/chronoai-shining/L4H-20261222-080621-9C5D-MonochromaticEmptyTrianglesFiveFourthsBound/tree/7b8ea0e374ef162b0c4e493da68cd4ce5a60ed9e/lean/research/triangulation-certificates)
under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The adaptation
retains the layer and hull estimates, proves the geometric inputs, makes the
intermediate declarations private, and gives the explicit constant as part
of the theorem statement.

The original Lean layer count and the four files `HullLayer.lean`,
`BlueOnEdges.lean`, `FanDiscrepancy.lean`, and `OrderCounting.lean`
are adapted in `MonochromaticEmptyTriangles/CountingLayers.lean`.
The full [CC BY 4.0](../../docs/reports/licenses/monochromatic-empty-triangles/cc-by/LICENSE.txt)
and [Apache 2.0](../../docs/reports/licenses/monochromatic-empty-triangles/apache/LICENSE.txt)
licenses accompany the respective contributions. Replace the adaptations
when the adopted Mathlib revision contains a verified statement implying
the same finite point-set bound with the same hypotheses and explicit
constants, and the topic's exact-target check passes with that replacement.

## Verified locator

https://cccg.ca/proceedings/2008/paper18.pdf
gives the order and discrepancy lemmas on page 2 and Theorem 4 across
pages 2–3 of the PDF.
