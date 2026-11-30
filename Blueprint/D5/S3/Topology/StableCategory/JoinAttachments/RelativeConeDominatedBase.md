# Dominated deletions of a relative cone base

## Abstract

Dominated deletions of a relative cone base

**Theorem 1.1 (Dominated base deletions preserve categorical cover sizes at every depth).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase.coneCoverAt_iff_of_deletions`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase.coneCoverAt_iff_of_deletions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Adjoin the dominator on each old support containing the deleted vertex, then erase the vertex. Apply the same comparisons to the exterior flags. The smaller cone retracts from the original cone through a finite fence, and the fence lifts through each ordinary subdivision.

**Theorem 1.2 (A nontrivial strongly minimal base of dimension at most two gives stable category two).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase.stable_category_two_of_deletions_to_undominated_base`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase.stable_category_two_of_deletions_to_undominated_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

If dominated deletions leave a nonempty base of dimension at most two without isolated or dominated vertices, the original relative cone has stable category two. The upper bound uses the triangle antichain, and the lower bound fixes distinct original vertices through all subdivision depths.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase.coneCoverAt_iff_of_deletions`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase.stable_category_two_of_deletions_to_undominated_base`
- Dependency: [D5/S3/Topology/RelativeConeRigidity](../../RelativeConeRigidity.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleTree](../CappedCycleTree.md)
- Dependency: [D5/S3/Topology/StableCategory/FacetIntersections/FacetIntersectionCover](../FacetIntersections/FacetIntersectionCover.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition](RelativeConeFacePartition.md)
- Dependency: [D5/S3/Topology/StableCategory/SupportedVertexFold](../SupportedVertexFold.md)
