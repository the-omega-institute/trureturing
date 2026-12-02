# Stable category of trees of capped cycles

## Abstract

Stable category of trees of capped cycles

**Theorem 1.1 (A tip edge confines every coface to its cap).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTree.subset_cap_of_tipEdge`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTree.subset_cap_of_tipEdge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The two tips have cyclic distance two, which identifies their common cap.

**Theorem 1.2 (Arbitrary tetrahedral gluings give two categorical pieces).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTree.two_cover_of_capped_cycle_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTree.two_cover_of_capped_cycle_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Extend the categorical partition through each simplex gate. Apply the lower-cover theorem at the second ordinary subdivision.

**Theorem 1.3 (Two rigid original vertices force two pieces at every depth).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTree.cover_lower_of_rigid_subcomplex`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTree.cover_lower_of_rigid_subcomplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

A one-piece cover gives a contiguity chain to a constant. Its restriction to the rigid subcomplex fixes both original vertices.

**Theorem 1.4 (The stable category of a nonempty capped-cycle gluing is two).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleTree.stable_category_two_of_capped_cycle_gluing`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleTree.stable_category_two_of_capped_cycle_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Each block has a facet separating any two distinct vertices. All such facets remain maximal in the gluing, so two original vertices give an all-depth lower bound. The two-cover attains it at depth two.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTree.cover_lower_of_rigid_subcomplex`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTree.stable_category_two_of_capped_cycle_gluing`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTree.subset_cap_of_tipEdge`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleTree.two_cover_of_capped_cycle_gluing`
- Dependency: [D5/S3/Topology/BarycentricBaseRigidity](../BarycentricBaseRigidity.md)
- Dependency: [D5/S3/Topology/GraphSubdivisionIntervals](../GraphSubdivisionIntervals.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedConeAttachment](CappedConeAttachment.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleSupport](CappedCycleSupport.md)
