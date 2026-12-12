# The exact curvature coefficient for the inner weight alone

## Abstract

Evaluate the limiting curvature when only the inner weight is positive

**Theorem 1.1 (A unique positive-depth minimizer determined by a polynomial root).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureInnerCurvatureLimit.pure_inner_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureInnerCurvatureLimit.pure_inner_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set the anchor and outer weights to zero and fix the inner weight β > 0. There is a unique real r > 2 at which −12r⁶ + 88r⁵ − 172r⁴ + 192r³ − 255r² + 234r − 72 vanishes. Put L = β · 8(1 + r)⁵(2r − 3) divided by r²(3r − 4)(2r² + 3).

For 0 < c ≤ 1, let m(c) be the supremum of the real m for which the transformed cost F(a,b) minus m(a² + b²)/2 is convex on 0 < a < b ≤ c. The quantity c⁵m(c) tends to L as c decreases to zero. The directional second derivative of G(u,v) = β divided by u²(v − u), over 0 < u < v ≤ 1 and Euclidean unit directions, attains its minimum L. Every minimizing depth pair equals (r/(1 + r), 1).

The capped curvature limit locates all minima at v = 1. Set r = u/(1 − u) there. After dividing by β, the Hessian is 2(1 + r)⁵/r⁴ times the symmetric matrix with diagonal r² − 2r + 3 and r² and off-diagonal r − r². The scaled determinant divided by the trace gives a lower bound of 30 for 0 < r ≤ 2. The ratio 5 and the direction proportional to (1, 21/25) give a curvature below 30.

On r > 2 the two eigenvalues are distinct. Differentiating the scaled smaller eigenvalue and eliminating it with the characteristic equation gives the displayed polynomial. Substituting r = 2 + x and dividing by x³ yields an equality between a strictly decreasing function and a strictly increasing function on x > 0. The smaller eigenvalue at this root gives L.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureInnerCurvatureLimit.pure_inner_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
