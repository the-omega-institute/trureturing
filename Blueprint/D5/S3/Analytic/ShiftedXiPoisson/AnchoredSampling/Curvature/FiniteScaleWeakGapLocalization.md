# Finite-scale weak-gap curvature across the radial threshold

## Abstract

Finite-scale localization of weak-gap Hessian samples

**Theorem 1.1 (Finite-scale localization of near-minimizing samples).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization.finite_scale_weak_gap_localization`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization.finite_scale_weak_gap_localization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use cap 0<c<1, normalized weights (1,t⁵s,t⁵(1−s)) and depths 0<u<v≤1. Let H be the actual Hessian at depths u<v and unit direction d. Let y(W)>0 minimize the centered profile and put g=(v−u)/2, m=(u+v)/2, m*=1−t max(W,y(W)), and Δ=|c−ρ|+t+(H−Q)/(t²P(W)). For Δ sufficiently small, uniformly in the offset and weight split, |g/(t y(W))−1|+|m−m*|/(t y(W))≤C√Δ and (d₁+d₂)²/(t²P(W))≤CΔ. The theorem also supplies the relative infimum error bound at scale |c−ρ|+t.

The local lower estimate retains the scalar profile excess, the radial loss from projecting ρ/c onto m≤1−g, and the direction penalty. The finite-scale infimum bound budgets their sum. Scalar stability controls the relative half-gap. The radial loss has both a squared displacement term and a linear term proportional to the distance of ρ/c above the cap. This linear term controls the mean when the optimizer tends to zero far below the threshold. The projection varies at most by the change in half-gap, which transfers the bound to m*.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization.finite_scale_weak_gap_localization`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeightedComparison](FiniteScaleWeightedComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial](FixedCapAnchorRadial.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap](ProfileHalfGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RelativeProfileStability](RelativeProfileStability.md)
