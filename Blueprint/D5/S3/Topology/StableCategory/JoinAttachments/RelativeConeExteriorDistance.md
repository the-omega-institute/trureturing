# Exterior transitions in a relative derived cone

## Abstract

Exterior transitions in a relative derived cone

**Theorem 1.1 (A fixed literal trace constrains exterior transitions).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance.positive_of_fixed_literal_coface`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance.positive_of_fixed_literal_coface` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

An order map that fixes a literal trace must keep that trace in the image of each of its cofaces. A purely exterior face is incomparable to every literal face. This forces any flag below such a coface, and any flag containing it, to retain some old support in its image.

**Theorem 1.2 (A literal support and its exterior label have distance four).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance.singleton_literal_exterior_edist`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance.singleton_literal_exterior_edist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

In the comparability graph on nonempty chains, no walk of length at most three connects a fully literal flag to a purely exterior flag. The four-step walk through the mixed face containing a support and its label attains the bound for their singleton flags.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance.positive_of_fixed_literal_coface`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance.singleton_literal_exterior_edist`
- Dependency: [D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression](../FacetIntersections/ForestCompression.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition](RelativeConeFacePartition.md)
- Dependency: [D5/S3/Topology/StableCategory/RelativeCoverNecessity](../RelativeCoverNecessity.md)
