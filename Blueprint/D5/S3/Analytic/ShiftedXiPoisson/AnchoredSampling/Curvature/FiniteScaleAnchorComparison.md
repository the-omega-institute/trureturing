# The anchor contribution and the mean component

## Abstract

Finite-scale anchor comparison with directional coercivity

**Theorem 1.1 (Local bounds for the actual anchor Hessian).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleAnchorComparison.finite_scale_anchor_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleAnchorComparison.finite_scale_anchor_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be a real root of the anchor cubic. The isolated root lies in (0,1). There are constants C≥0, κ>0 and η>0 valid for all caps 0<c<1 and mean depths with E=|c−ρ|+1−m<η. Take half-gap g≥0 with g<m and m+g≤1. Put A=(30ρ²−33ρ+36)/(1−ρ). The anchor-only normalized line Hessian at (m−g,m+g) in every Euclidean unit direction d is bounded below by the repeated-depth curvature plus (A−CE)g²+κ(d₁+d₂)², where κ>0. In the unit anti-diagonal direction it is bounded above by the same curvature plus (A+CE)g².

In the orthonormal mean and gap directions, the two diagonal entries have a positive separation at the reference point. Locally the separation is at least half its reference value. Completing the square retains half the local separation on the mean component. The mixed entry is proportional to g. Its coefficient vanishes at the reference point. The two gap coefficients are locally Lipschitz, and feasibility gives g≤1−m.

Subtracting the repeated-depth baseline at z=min(1,ρ/c) permits the finite-scale radial comparison to control the radial increment. The inverse-cube contribution still needs its own quantitative comparison before these estimates control the full infimum.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleAnchorComparison.finite_scale_anchor_comparison`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleRadialComparison](FiniteScaleRadialComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap](FixedCapWeakGap.md)
