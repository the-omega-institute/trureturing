# Smarandache's Open Problem 9.2 sphere inclusion

## Abstract

A point on the proposed sphere requires tangent contact at every possible common point.

**Definition 1.1 (Euclidean three-space).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.Point3`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.Point3` (`✓ std3`).

*Citation.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

Points have three real Cartesian coordinates.

**Definition 1.2 (Squared Euclidean distance).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.distSq`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.distSq` (`✓ std3`).

*Citation.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

Sum the squares of the three coordinate differences. Equality to a positive squared radius specifies membership in a sphere surface.

**Definition 1.3 (Line through a common point and the candidate).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.linePoint`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.linePoint` (`✓ std3`).

*Citation.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

For distinct points A and X, the parameter t ranges over all reals in A + t(X − A). In the claim A belongs to the common circle and X is outside it, so they are distinct.

**Definition 1.4 (Internal division).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.divisionPoint`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.divisionPoint` (`✓ std3`).

*Citation.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

For P ≠ Q and k > 0, the point (P + kQ)/(1 + k) lies between the endpoints. Its distances from P and Q are respectively k/(1 + k) and 1/(1 + k) times |P − Q|. The same formula places O between the sphere centers.

**Definition 1.5 (Common sphere surface points).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.onCommon`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.onCommon` (`✓ std3`).

*Citation.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

Subtracting the two squared-distance equations confines the intersection to an affine plane perpendicular to the line of centers. The section of the first sphere in this plane is a circle of positive radius when it contains two distinct points. Every point in the circle has the same distance to O on the line of centers.

**Definition 1.6 (The full sphere-surface inclusion).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.claim`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.claim` (`✓ std3`).

*Citation.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

For every pair of distinct centers, positive squared radii, and positive k, assume two distinct points lie on both surfaces. For any common point A₀, take any X outside the common circle with |X − O|² = |A₀ − O|². The inclusion requires a common point A and points M₁ and M₂ on the respective sphere surfaces on one line through A. Each Mᵢ differs from A, the segment has distinct endpoints, and X internally divides it in the ratio k. Internal division puts X on that line, so the entire line is parametrized by A and X. A₀ fixes the candidate radius, and A can be any common point.

**Theorem 1.7 (Refutation by tangent contact).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/smarandache-2010-sphere-inclusion-9-2` (refuted) by `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"smarandache-2010-sphere-inclusion-9-2","declaration_gid":"D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

Take O₁ = (0,0,0), O₂ = (2,0,0), both squared radii equal to 2, and k = 1. The common points (1,1,0) and (1,0,1) are distinct. The candidate sphere has center (1,0,0) and radius 1. Its point X = (2,0,0) is outside the common circle.

Subtract the sphere equations to obtain A = (1,b,c) with b² + c² = 1 for every possible common point. The squared distance from A + t(X − A) to O₁ is (1 + t)² + (1 − t)²(b² + c²) = 2 + 2t². Membership in the first sphere forces t = 0 and M₁ = A, contrary to the source's requirement of an “other” intersection.

This resolves the stated inclusion under distinct intersections. The interpretation that counts a tangent contact twice and the full ratio-division locus are separate questions.

## References

- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.Point3`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.claim`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.distSq`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.divisionPoint`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.linePoint`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.onCommon`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.result`
