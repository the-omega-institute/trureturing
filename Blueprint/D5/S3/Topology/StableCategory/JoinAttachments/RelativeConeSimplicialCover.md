# Simplicial covers of prescribed relative cones

## Abstract

Simplicial covers of prescribed relative cones

**Theorem 1.1 (Two-cover certificates lift through simplicial coverings).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover.two_cover_of_simplicial_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover.two_cover_of_simplicial_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Each nonempty simplex lifts uniquely through a prescribed lift of one of its vertices. Lift the complement fence in both directions and lift each contiguous comparison inside the common image simplex. The nested carriers lift at the terminal vertex maps. These data give a categorical two-cover at ordinary depth two on the original upstairs triangulation.

**Theorem 1.2 (The all-depth lower bound also lifts from an undominated base).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover.stable_category_two_above_undominated_base`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover.stable_category_two_above_undominated_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

A domination upstairs projects to a domination downstairs. Injectivity on an upstairs simplex then identifies the original vertex with its proposed dominator. Nonisolated vertices stay nonisolated, so the same rigidity theorem applies at every ordinary depth.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover.stable_category_two_above_undominated_base`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover.two_cover_of_simplicial_cover`
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers](RelativeConeNestedCarriers.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSubcomplexGluing](RelativeConeSubcomplexGluing.md)
