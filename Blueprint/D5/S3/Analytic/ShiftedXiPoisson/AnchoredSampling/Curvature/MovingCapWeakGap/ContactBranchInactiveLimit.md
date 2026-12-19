# The inactive contact regime

## Abstract

Signed angular disagreement far above the contact threshold

**Theorem 1.1 (Disagreement volume far above the contact threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchInactiveLimit.unbounded_inactive_branch_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchInactiveLimit.unbounded_inactive_branch_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the radial root, contact threshold W*, and signed disagreement event at the attained Hessian infimum plus s²t². As t tends to zero from above, suppose w→k, s→0 with s eventually positive, and (w−W*(t))/s→+∞. For every eventually attaining reference, vol(E)/(ts³) tends to 32k/(3G₀√H).

The depth gap in units of s tends to positive infinity and the contact multiplier is eventually zero. Each fixed centered depth pair becomes feasible, so the reflected slice has the full elliptical limit with density 8Dk|v|/G₀ away from the unit energy level. Integrating |v| over Hu²+Dv²<1 gives 4/(3D√H).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchInactiveLimit.unbounded_inactive_branch_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchFiniteLimit](ContactBranchFiniteLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit](ContactDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier](ContactMultiplier.md)
