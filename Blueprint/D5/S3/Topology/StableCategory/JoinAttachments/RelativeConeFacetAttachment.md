# Facet attachments of relative cone covers

## Abstract

Facet attachments of relative cone covers

**Theorem 1.1 (Compressed face contractions extend across facet attachments).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.compressed_contracts_of_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.compressed_contracts_of_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

The complexes share a facet of rank at least four. Assume the child-only vertices precede every parent vertex, the child has the specified fold data, and the compressed parent contracts in the parent. The child fold fixes the interface vertices. Changing one source vertex at a time bounds every parent comparison by one less than the facet rank, so it survives puncturing.

**Theorem 1.2 (The attached base gives stable category two).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.stable_category_two_of_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.stable_category_two_of_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Under the attachment hypotheses, take a fresh apex and an endpoint that is a parent vertex. If the attached base is pure of the given rank and each ridge belongs to a second facet, the contraction gives a categorical two-cover at an ordinary depth. Purity and the second facet at each ridge give the lower bound at every depth, so the stable category is two.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.compressed_contracts_of_attachment`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment.stable_category_two_of_attachment`
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundaryUniform](RelativeConeCyclicBoundaryUniform.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours](RelativeDerivedConeColours.md)
