# The gap component at collision

## Abstract

Finite-scale regularization of the inverse-cube Hessian

**Theorem 1.1 (Uniform bound on the regularized inner and outer mixture).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleGapComparison.finite_scale_gap_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleGapComparison.finite_scale_gap_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix 0<ρ<1. For 0<c<1 and 0<u<v≤1, write g=(v−u)/2 and E=|c−ρ|+1−u. Let Hₛ be the mixture of the inner-only and outer-only normalized line Hessians with weights s and 1−s. There exist C≥0 and η>0 such that for E<η, every s in [0,1] and every Euclidean unit direction d satisfy |g³Hₛ−b(1−(d₁+d₂)²/2)|≤CE, where b=(ρ²−2ρ+4)/(4(2−ρ)(1−ρ)).

After multiplication by g³, the second derivative of the residue has a factor g² and the first derivative has a factor g. The remaining term is the residue times ((d₂−d₁)/2)². Both pure residues equal 2b at (ρ,1,1). Local operator norm bounds control the derivative terms uniformly over unit directions. Local Lipschitz bounds control the residue error. Convex averaging preserves the common estimate.

The leading term is zero in the mean direction and equals b in the anti-diagonal direction. Combining the estimate with the anchor bound requires controlling the loss in the gap component by the retained mean-direction penalty and proving a matching upper bound for the weighted infimum.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleGapComparison.finite_scale_gap_comparison`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap](FixedCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap](MovingCapWeakGap.md)
