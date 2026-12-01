# Extending both colours across a cone

## Abstract

Extending both colours across a cone

**Theorem 1.1 (The child trace gives two relative fences).**

Lean statement: `D5/S3/Topology/StableCategory/DynamicConeTrace.dynamic_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/DynamicConeTrace.dynamic_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Keep the old colours and classify each new face by its trace. Adjoining the apex and then intersecting with the shared support contracts blue into the old blue region. The same two comparisons contract red into the old red region together with the defective traces.

**Theorem 1.2 (Old contacts at the largest defect give an exact test).**

Lean statement: `D5/S3/Topology/StableCategory/DynamicConeTrace.relative_red_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/DynamicConeTrace.relative_red_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

A relative endpoint has to send the largest defect above every old red contact. Conversely, intersect a common upper bound with the largest defect and use it as the endpoint for every new trace.

**Theorem 1.3 (Unions of contacts give an exact test for several defects).**

Lean statement: `D5/S3/Topology/StableCategory/DynamicConeTrace.relative_fence_iff_old_cofaces_of_contacts`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/DynamicConeTrace.relative_fence_iff_old_cofaces_of_contacts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

When every defective trace contains an old red contact, the union of its contacts is the canonical candidate for a decreasing row. The row exists precisely when each such union lies in an old face.

**Theorem 1.4 (The old marks can contract both gate contacts).**

Lean statement: `D5/S3/Topology/StableCategory/DynamicConeTrace.categorical_of_old_mark_contacts`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/DynamicConeTrace.categorical_of_old_mark_contacts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Take the union of the old minimal red marks below an input face. The row is decreasing and lands in the old red region when the marks below each defective trace have a common old coface. This contracts the entire red region even in some cases where fixing every old red face prevents a fold.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/DynamicConeTrace.categorical_of_old_mark_contacts`
- Truth anchor: `D5/S3/Topology/StableCategory/DynamicConeTrace.dynamic_extension`
- Truth anchor: `D5/S3/Topology/StableCategory/DynamicConeTrace.relative_fence_iff_old_cofaces_of_contacts`
- Truth anchor: `D5/S3/Topology/StableCategory/DynamicConeTrace.relative_red_iff`
- Dependency: [D5/S3/Topology/StableCategory/FacetClusterFold](FacetClusterFold.md)
- Dependency: [D5/S3/Topology/StableCategory/MarkCofaceNerve](MarkCofaceNerve.md)
- Dependency: [D5/S3/Topology/StableCategory/MovingAnchorMixedCone](MovingAnchorMixedCone.md)
