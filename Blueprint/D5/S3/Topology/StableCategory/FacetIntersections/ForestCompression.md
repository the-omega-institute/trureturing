# Two categorical sets from forest facet intersections

## Abstract

Two categorical sets from forest facet intersections

**Theorem 1.1 (A forest with connected maximal traces retracts to height two).**

Lean statement: `D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression.exists_height_two_retract`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression.exists_height_two_retract` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Stable categorical two-covers from facet intersections*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026stablecategoryfacetintersections.md>.

*Commentary.*

Choose a nonisolated leaf. First send a maximal point with singleton trace at the leaf to that leaf. The only neighbor then gives a comparable retraction of the leaf, and the surviving traces stay connected.

**Theorem 1.2 (Forest facet intersections give a stable categorical two-cover).**

Lean statement: `D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression.has_stable_two_cover_of_forest_facet_intersections`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression.has_stable_two_cover_of_forest_facet_intersections` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Stable categorical two-covers from facet intersections*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026stablecategoryfacetintersections.md>.

*Commentary.*

Colour faces by the size of the intersection of their containing facets. On the large region, retract through the forest of proper intersections. The small region also factors through an order of height at most two.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression.exists_height_two_retract`
- Truth anchor: `D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression.has_stable_two_cover_of_forest_facet_intersections`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/ForestPacking](../../../Combinatorics/Graph/Walks/ForestPacking.md)
- Dependency: [D5/S3/Topology/StableCategory/FacetIntersections/FacetIntersectionCover](FacetIntersectionCover.md)
