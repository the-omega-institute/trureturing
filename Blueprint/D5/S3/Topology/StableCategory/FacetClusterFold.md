# Relative folds from overlaps of facet links

## Abstract

Relative folds from overlaps of facet links

**Theorem 1.1 (Overlapping link cycles supply a relative fold).**

Lean statement: `D5/S3/Topology/StableCategory/FacetClusterFold.relative_fence_of_link_cycles`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/FacetClusterFold.relative_fence_of_link_cycles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

In a cluster covered by fewer than d ordered link cycles, each successive overlap along a ridge loses at most one common vertex. A support path crossing the dual cut confines each shared vertex to the separating facet. Sending the remaining cluster vertices to the common vertex gives a fence fixing the retained complex.

**Theorem 1.2 (Two root cones give a categorical lower cover of the full complex).**

Lean statement: `D5/S3/Topology/StableCategory/FacetClusterFold.categorical_two_cover_of_root_cones`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/FacetClusterFold.categorical_two_cover_of_root_cones` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Peel the clusters in reverse order by relative fences and pull back each root cone along the final order map. The pullbacks are lower sets and their contractions finish at the two cone vertices.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/FacetClusterFold.categorical_two_cover_of_root_cones`
- Truth anchor: `D5/S3/Topology/StableCategory/FacetClusterFold.relative_fence_of_link_cycles`
- Dependency: [D5/S3/Topology/BarycentricGraphDistance](../BarycentricGraphDistance.md)
- Dependency: [D5/S3/Topology/StableCategory/RelativeCoverNecessity](RelativeCoverNecessity.md)
- Dependency: [D5/S3/Topology/SubdivisionCategoricalCover](../SubdivisionCategoricalCover.md)
