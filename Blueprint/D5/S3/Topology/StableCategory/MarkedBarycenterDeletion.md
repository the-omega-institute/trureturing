# Deleting barycentres of marked faces

## Abstract

Deleting barycentres of marked faces

**Theorem 1.1 (Replacement by the unique facet is contiguous to the identity).**

Lean statement: `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.replaceMarked_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.replaceMarked_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Every face in a flag containing a mark lies below that mark's unique facet. All replacements in the flag therefore adjoin the same face. The map lands in the induced deletion and fixes its vertices.

**Theorem 1.2 (The deletion inclusion stays noncategorical under subdivision).**

Lean statement: `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.iteratedDeletion_not_categorical`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.iteratedDeletion_not_categorical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Subdivision transports the contiguity from the identity to the replacement. A contraction of the induced deletion would contract the ambient identity, contradicting rigidity at two distinct original vertices.

**Theorem 1.3 (Six opposite-tip marks give an explicit obstruction).**

Lean statement: `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.cappedCycleSix_deletion_not_categorical`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.cappedCycleSix_deletion_not_categorical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The twelve listed facets separate every pair of vertices and give each opposite-tip edge a unique cofacet. The resulting avoiding inclusion stays noncategorical at every further ordinary subdivision.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.cappedCycleSix_deletion_not_categorical`
- Truth anchor: `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.iteratedDeletion_not_categorical`
- Truth anchor: `D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.replaceMarked_spec`
