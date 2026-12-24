# Ratio points on skew ellipsoid secants

## Abstract

Interior of the strict skew secant-ratio locus for two ellipsoids.

**Definition 1.1 (Attainment on a skew secant).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid.SkewAttainsAt`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid.SkewAttainsAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

For k > 0 take a common anchor A and points B₁ and B₂ on the respective ellipsoids. The three points are pairwise distinct and collinear. Their line is skew to the line through the centers c₁ and c₂. The ratio point is (B₁ + kB₂)/(1 + k).

**Theorem 1.2 (Nonempty interior for nonproportional ellipsoids).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid.interior_nonempty_euclidean`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid.interior_nonempty_euclidean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

In real Euclidean three-space, suppose the two ellipsoids have distinct centers, positive definite nonproportional quadratic parts and a common point with independent normals. For every k > 0 the strict skew secant-ratio locus has nonempty ambient interior.

A regular arc of common zeros contains a transverse point off the axis because the first quadratic restricts to a nonzero quadratic polynomial along the axis. At that anchor a linear form annihilates the plane spanned by the center displacement and the displacement to the anchor. It can be kept nonzero together with the strict secant factors and the tangent factor because they all restrict to polynomials on affine lines in direction space.

The nonzero tangent factor gives a nonzero derivative of the residual along the common arc. The implicit function theorem then selects an anchor for each nearby ratio point. Linear independence of the axis direction, the displacement to the anchor and the secant displacement persists at the selected anchor and point.

## References

- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid.SkewAttainsAt`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid.interior_nonempty_euclidean`
- Dependency: [D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus](SmarandacheSkewSphereLocus.md)
- Dependency: [D5/S3/Geometry/Metric/SmarandacheVariableAnchor](SmarandacheVariableAnchor.md)
