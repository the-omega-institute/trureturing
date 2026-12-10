# Graph coordinates for skew planes

## Abstract

Three complementary planes determine coordinates for the whole family.

**Theorem 1.1 (Graph coordinates for a family of complementary subspaces).**

Lean statement: `D5/S3/Geometry/Projective/SkewPlaneCoordinates.normalize_pairwise_complementary_planes`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Projective/SkewPlaneCoordinates.normalize_pairwise_complementary_planes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giuseppe Favacchio; Jake Kettinger (2026). *Collinearly complete sets and finite subgroups from configurations of skew n-planes in P^(2n+1)_K*. DOI: [10.48550/arXiv.2607.11259](https://doi.org/10.48550/arXiv.2607.11259). URL: <https://arxiv.org/html/2607.11259v1#S2.Thmtheorem10>.

*Commentary.*

Index the vector subspaces of a finite-dimensional complex space by an option type. Distinct indices give complementary subspaces. Choose two distinct ordinary indices for zero and identity and a finite coordinate index type whose cardinality equals the rank of the zero subspace. A complex linear equivalence of the ambient space with two copies of the coordinate space sends the distinguished subspace to the vertical subspace and sends every ordinary subspace to a matrix graph. The chosen ordinary graphs are zero and identity. Differences of matrices at distinct ordinary indices are invertible.

Use the zero and vertical subspaces as the ambient direct sum. Projection along the vertical subspace identifies each ordinary subspace with the first summand. The identity subspace provides the identification of the two summands. A vector in the kernel of a matrix difference belongs to both graphs, so the difference map is injective and hence invertible in finite dimension.

## References

- Truth anchor: `D5/S3/Geometry/Projective/SkewPlaneCoordinates.normalize_pairwise_complementary_planes`
