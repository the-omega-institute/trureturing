# The weighted angle split

## Abstract

Two positive sine-square terms have a unique minimizing split on a strictly acute segment.

**Theorem 1.1 (The unique split).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum.weighted_angle_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum.weighted_angle_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let h,k > 0 and 0 < L < π/2. On 0 ≤ s ≤ L, minimize h sin² s + k sin²(L − s). Put Q = √((h + k)² − 4hk sin² L). The unique minimizer is s₀ = (L + arcsin((k − h) sin L / Q))/2 and lies in (0,L). Its cost is C(h,k;L) = (h + k − Q)/2. The doubled-angle expression is (h + k − Q cos(2(s − s₀)))/2, giving strict inequality at every other split.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum.weighted_angle_minimum`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity](ArcRigidity.md)
