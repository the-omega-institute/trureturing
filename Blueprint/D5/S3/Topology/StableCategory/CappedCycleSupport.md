# Folding supports in capped cycles

## Abstract

Folding supports in capped cycles

**Theorem 1.1 (A retained centre dominates a link when all incident caps omitting it lose a tip).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_centre_mem_of_missing_tips`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_centre_mem_of_missing_tips` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Each such cap restricts to a face of the core. All other incident caps already contain the centre.

**Theorem 1.2 (A cap missing a tip exposes its omitted centre as a dominator).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_capCentre_mem_of_missing_tip`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_capCentre_mem_of_missing_tip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The three caps incident to a link vertex omit distinct centres. Losing a tip of one of them therefore lets all faces through that link be enlarged by its omitted centre, if retained.

**Theorem 1.3 (A link next to a gap can fold to its own retained residue centre).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_residueCentre_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_residueCentre_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The missing neighbour is a missing tip of the cap pivoted at the link vertex.

**Theorem 1.4 (A proper link support folds while preserving a consecutive protected path).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSupport.folds_to_protectedSupport`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSupport.folds_to_protectedSupport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The complement of the protected path has a selected and a missing vertex whenever a deletion is needed. A transition gives the next fold. Finite induction preserves all centres and the protected path.

**Theorem 1.5 (Proper capped-cycle supports with the centres are categorical).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSupport.categorical_of_proper_support`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSupport.categorical_of_proper_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The vertex folds induce a fence of order maps on nonempty faces. At the surviving path of at most three links, at most one cap retains both tips. A centre of that cap cones off the terminal support.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSupport.categorical_of_proper_support`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSupport.folds_to_protectedSupport`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_capCentre_mem_of_missing_tip`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_centre_mem_of_missing_tips`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSupport.insert_residueCentre_mem`
- Dependency: [D5/S3/Topology/BarycentricGraphDistance](../BarycentricGraphDistance.md)
- Dependency: [D5/S3/Topology/ConnectedCategoryGraft](../ConnectedCategoryGraft.md)
