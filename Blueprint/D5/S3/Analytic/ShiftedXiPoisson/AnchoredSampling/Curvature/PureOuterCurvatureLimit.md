# The exact curvature coefficient for the outer weight alone

## Abstract

Evaluate the limiting curvature when only the outer weight is positive

**Theorem 1.1 (The extended depth boundary attains the limiting curvature).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit.pure_outer_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit.pure_outer_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set the anchor and inner weights to zero and fix the outer weight γ > 0. For 0 < c ≤ 1, let m(c) be the supremum of the real m for which the transformed cost F(a,b) minus m(a² + b²)/2 is convex on 0 < a < b ≤ c. Then c⁵m(c) tends to L = γ(7 − √41) as c decreases to zero.

The limiting cost is G(u,v) = γ divided by v²(v − u). On the extended triangle 0 ≤ u < v ≤ 1 and over Euclidean unit directions, the directional second derivative reaches L at (0, 1). Every other depth pair gives strictly greater curvature in every unit direction. In particular the infimum is approached at the boundary from legal positive inner depths.

At all normalized scales 0 ≤ c ≤ 1, the Hessian floor in a unit direction is 3γ divided by 8v²(v − u). It bounds the minima to a common compact set separated from the collision diagonal while permitting u = 0. Joint continuity gives convergence of the minima. Continuity from legal depths and the Hessian criterion identify the extended minimum with the rescaled physical modulus.

At c = 0, write g = (v − u)/v. The Rayleigh form after division by γ is v⁻⁵ times the form on v = 1. A sum of squares compares the latter to its value at g = 1, whose matrix has diagonal 2 and 12 and off-diagonal −4. Its smaller eigenvalue is 7 − √41. Strictness holds if g < 1 or v < 1.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit.pure_outer_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual](../WeightedOuterResidual.md)
