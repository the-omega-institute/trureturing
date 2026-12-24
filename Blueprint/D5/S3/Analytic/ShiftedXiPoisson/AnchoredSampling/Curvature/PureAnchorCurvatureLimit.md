# The exact curvature coefficient for the anchor weight alone

## Abstract

Evaluate the limiting curvature when only the anchor weight is positive

**Theorem 1.1 (The extended depth corner attains the limiting curvature).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit.pure_anchor_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit.pure_anchor_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set the inner and outer weights to zero and fix the anchor weight α > 0. For 0 < c ≤ 1, let m(c) be the supremum of the real m for which the transformed cost F(a,b) minus m(a² + b²)/2 is convex on 0 < a < b ≤ c. Then c⁵m(c) tends to 4α as c decreases to zero.

The limiting cost is G(u,v) = α(u⁻²v⁻¹ + u⁻¹v⁻²). On 0 < u ≤ v ≤ 1, its second derivative in every Euclidean unit direction is at least 4α. A unit direction parallel to (1, −1) attains equality at (1, 1). Every other depth pair gives strictly greater curvature in every unit direction. The corner is approached by strictly ordered depths.

At finite normalized scales 0 ≤ c ≤ 1/2, the anchor cost extends smoothly across the equal-depth boundary. The logarithmic curvature of the first summand and convexity of the second give a unit-direction floor of 3α/(4u²v). This separates the minima from u = 0 on a common compact set. Joint continuity gives convergence of the minima, and density of the strictly ordered depths connects them to the rescaled physical modulus.

The limiting Rayleigh form scales by v⁻⁵. On the edge v = 1, its derivative with respect to x = 1/u is strictly positive on unit directions by a sum of squares. At x = 1, the matrix after division by α has diagonal 8 and off-diagonal 4, so its smaller eigenvalue is 4.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit.pure_anchor_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit](PureOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual](../WeightedOuterResidual.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../../AnchoredSamplingWeightedTransition.md)
