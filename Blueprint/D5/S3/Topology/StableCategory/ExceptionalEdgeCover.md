# Categorical covers from exceptional edges

## Abstract

Categorical covers from exceptional edges

**Theorem 1.1 (A unique marked predecessor gives a two-cover).**

Lean statement: `D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_marks`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_marks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The points above marks split into incomparable groups indexed by their unique marked predecessor. Each group moves down to its mark. Ambient paths merge the constants by moving one group at a time. If the remaining region is categorical, two ordinary subdivisions turn the two point regions into categorical lower sets.

**Theorem 1.2 (Cone attachments with exceptional edges).**

Lean statement: `D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_tree`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_tree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Delete all faces containing a marked edge. If the cone apex avoids the local marks, the remaining part of each piece is still a cone. An attaching simplex with at least three vertices and at most one marked edge has a conical surviving trace. The relative fences peel the pieces along those traces. The unique-mark criterion then gives a categorical lower two-cover after two ordinary subdivisions.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_marks`
- Truth anchor: `D5/S3/Topology/StableCategory/ExceptionalEdgeCover.hasCategoricalCover_double_subdivision_of_tree`
- Dependency: [D5/S3/Topology/StableCategory/FacetClusterFold](FacetClusterFold.md)
