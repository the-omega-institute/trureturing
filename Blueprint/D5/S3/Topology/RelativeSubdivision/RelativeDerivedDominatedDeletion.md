# Dominated deletions in relative derived subdivisions

## Abstract

Dominated deletions in relative derived subdivisions

**Theorem 1.1 (Deleting a dominated exterior vertex lifts to dominated deletions).**

Lean statement: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.relativeDerived_deletions`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.relativeDerived_deletions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

First enlarge exterior carriers by the dominator in decreasing size. Fold a carrier onto the old dominator when erasing the deleted vertex leaves a retained face. For all remaining carriers, erase the deleted vertex in increasing carrier size. The retained faces stay fixed, including when the retained subcomplex is not induced.

**Theorem 1.2 (A lifted strong collapse selects an old vertex from the final carrier image).**

Lean statement: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.relativeDerived_final_selector`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.relativeDerived_final_selector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Track the image of each exterior carrier under the corresponding old fold. Moving a label to a retained dominator preserves containment in that image. The terminal vertex is therefore selected from the final carrier.

## References

- Truth anchor: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.relativeDerived_deletions`
- Truth anchor: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion.relativeDerived_final_selector`
- Dependency: [D5/S3/Topology/RelativeDerivedContiguity](../RelativeDerivedContiguity.md)
- Dependency: [D5/S3/Topology/StableCategory/SupportedVertexFold](../StableCategory/SupportedVertexFold.md)
