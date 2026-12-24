---
bibkey: aichholzeraurenhammerhurtadokrasser2003compatible
authors: Oswin Aichholzer, Franz Aurenhammer, Ferran Hurtado, and Hannes Krasser
year: 2003
title: Towards compatible triangulations
doi: 10.1016/S0304-3975(02)00428-0
url: https://www.sciencedirect.com/science/article/pii/S0304397502004280
claim: Two planar point sets in general position with the same number of hull vertices admit compatible triangulations through eight points.
strata_touched:
  - D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight
license: citation-only
triage: anchor
---

# Compatible triangulations through eight points

## Verified locator

Aichholzer, Aurenhammer, Hurtado and Krasser, *Towards compatible
triangulations*, Theoretical Computer Science 296(1), 3–13 (2003).
Section 5 reports exhaustive verification through eight points. The
DOI is [10.1016/S0304-3975(02)00428-0](https://doi.org/10.1016/S0304-3975(02)00428-0).
The [publisher record](https://www.sciencedirect.com/science/article/pii/S0304397502004280)
identifies the journal version. The finite compatibility result is the
source of [Lean4Human's frozen BA5C target](https://github.com/lean4human/L4H-20261216-112701-BA5C-CompatibleTriangulationsThroughEightPoints/blob/8b102e8cf94d79adb4d105398b148e88228e0359/lean/targets/proposition/Target.lean).

## Formal scope

The Lean result checks the finite census in the kernel and reconstructs
both triangulations on their input coordinates. Each mesh covers the
convex hull, uses every vertex, and intersects facewise on the convex
hulls of the corresponding shared vertices. Compatibility identifies
the triangular faces under a bijection of labels.
