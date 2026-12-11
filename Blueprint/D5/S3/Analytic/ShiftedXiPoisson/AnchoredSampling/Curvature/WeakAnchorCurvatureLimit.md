# The fifth-root curvature law for a weak anchor weight

## Abstract

Determine the least curvature and minimizing depth for a weak anchor weight

**Theorem 1.1 (The limiting curvature and minimizing depth obey fifth-root laws).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakAnchorCurvatureLimit.weak_anchor_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakAnchorCurvatureLimit.weak_anchor_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix γ > 0 and set the inner weight to zero. For each positive anchor weight α, the least Euclidean unit-direction Hessian L(α) of G(u,v) = α(u⁻²v⁻¹ + u⁻¹v⁻²) + γ/[v²(v − u)] on 0 < u < v ≤ 1 is positive. Every attaining depth pair has v = 1. The optimal convexity modulus m(c) of the corresponding physical cost satisfies c⁵m(c) → L(α) as c decreases to zero at fixed weights.

Let s = (α/γ)^(1/5), k = (√41 − 5)/4, A = (6 − 20k + 20k²)/(1 + k²), B = 6/(1 + k²), and r₀ = (4B/A)^(1/5). As α decreases to zero, (L(α)/γ − (7 − √41))/s tends to 5Ar₀/4. For every selection of minimizing depths, u/s tends to r₀. For any attaining Euclidean unit direction (x,y), (y − kx)²/s tends to zero.

At the extended pure outer corner, the least eigenspace is spanned by (1,k). A trial in that direction with u proportional to s bounds the excess above the least eigenvalue by a constant times s. The outer Hessian controls both the depth and the distance to the least eigenspace. This keeps the first coordinate of a minimizing unit direction away from zero, so the anchor Hessian bounds u/s below by a positive constant.

On the resulting compact interval of ratios r = u/s, positive lower bounds on r and 1 − u control the reciprocal terms in the normalized correction. The squares of the two direction coordinates and their product converge to the values for the least eigenspace, giving the profile Ar + B/r⁴. Its excess over the unique minimum controls squared distance to r₀. A trial at r₀ and the nonnegative outer boundary excess give the matching upper and lower bounds. The same bounds squeeze the boundary excess divided by s to zero, giving the directional rate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakAnchorCurvatureLimit.weak_anchor_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit](PureAnchorCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit](PureOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit](WeakOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
