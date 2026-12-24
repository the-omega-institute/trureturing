# Favacchio Conjecture 5.16

## Abstract

At any base of a finite configuration of pairwise skew complex even-dimensional planes, a finite central-projection group is cyclic.

**Theorem 1.1 (Cyclicity of the finite central-projection group).**

$$\forall E: \operatorname{FiniteDimensionalComplexVectorSpace}, \forall J: \operatorname{FiniteType}, \forall n: \mathbb{N}, 2 \leq n \Rightarrow \left(\operatorname{Even}\left(n\right) \Rightarrow \left(\operatorname{dim}\left(E\right) = 2n + 2 \Rightarrow \forall L: J \to \operatorname{Submodule}\left(\mathbb{C}, E\right), (\forall a: J, \operatorname{dim}\left(\operatorname{L}\left(a\right)\right) = n + 1) \Rightarrow \left((\forall a: J, \forall c: J, a \neq c \Rightarrow \operatorname{Disjoint}\left(\operatorname{L}\left(a\right), \operatorname{L}\left(c\right)\right)) \Rightarrow \forall b: J, \operatorname{Finite}\left(\operatorname{ProjectionWordGroup}\left(L, b\right)\right) \Rightarrow \operatorname{IsCyclic}\left(\operatorname{ProjectionWordGroup}\left(L, b\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Projective/CentralProjectionWords.finite_projectionWordGroup_isCyclic` (`✓ std3`). ∎

*Resolves.* `Problems/favacchio-2026-conjecture-5-16` (proved) by `D5/S3/Geometry/Projective/CentralProjectionWords.finite_projectionWordGroup_isCyclic`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"favacchio-2026-conjecture-5-16","declaration_gid":"D5/S3/Geometry/Projective/CentralProjectionWords.finite_projectionWordGroup_isCyclic","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Giuseppe Favacchio (2026). *When is the general projection of a finite set of points a complete intersection?*. DOI: [10.48550/arXiv.2612.14960](https://doi.org/10.48550/arXiv.2612.14960). URL: <https://arxiv.org/html/2612.14960v1#S5.Thmtheorem16>.

*Acknowledgement.* Giuseppe Favacchio; Jake Kettinger (2026). *Collinearly complete sets and finite subgroups from configurations of skew n-planes in P^(2n+1)_K*. DOI: [10.48550/arXiv.2607.11259](https://doi.org/10.48550/arXiv.2607.11259). URL: <https://arxiv.org/html/2607.11259v1#S2.Thmtheorem10>.

*Commentary.*

Let n be even and at least two. In complex projective dimension 2n+1 take a finite family of pairwise skew n-planes and choose any member as the base. Each edge projects a point from its source to its target with the third plane as center. The identity is the empty word, and word composition requires matching planes at consecutive endpoints. If the subgroup of permutations on the base given by all closed words is finite, it is cyclic.

In vector coordinates the ambient complex space has dimension 2n+2 and every subspace has dimension n+1. Skewness gives zero pairwise vector intersection. Together with the dimensions, this gives pairwise complementarity and defines the projections.

For an edge, the linear projection sends a nonzero source vector to the unique target vector whose difference from it lies in the center. This image is nonzero because the source is complementary to the center. The target intersects the sum of the center and the source line in exactly the line of that image, giving the incidence description of the projected point.

With fewer than three planes every closed word is the identity. Otherwise normalize three planes to the vertical plane and the graphs of zero and identity. Conjugation by the plane charts transports the words in both directions, carrying the chosen base to its coordinate base. The finite coordinate group is cyclic because n+1 is odd.

## References

- Truth anchor: `D5/S3/Geometry/Projective/CentralProjectionWords.finite_projectionWordGroup_isCyclic`
- Dependency: [D5/S3/Geometry/Projective/NormalizedProjectionWords](NormalizedProjectionWords.md)
- Dependency: [D5/S3/Geometry/Projective/SkewPlaneCoordinates](SkewPlaneCoordinates.md)
