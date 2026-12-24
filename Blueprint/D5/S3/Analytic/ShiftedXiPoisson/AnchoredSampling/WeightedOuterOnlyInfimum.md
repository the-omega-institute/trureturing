# Nonattainment and convergence of sampling ratios

## Abstract

The infimum with only outer-reading uncertainty

**Theorem 1.1 (Exact infimum and the limit of minimizing designs).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterOnlyInfimum.weighted_outer_only_infimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterOnlyInfimum.weighted_outer_only_infimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any fixed scale 0 < t ≤ 1 with outer tolerance γ > 0 and both other tolerances zero, the original inverse cost has infimum L = 4γ(1 + √(1 − t)) over 0 < x < y ≤ 1. Every legal pair has strictly higher cost. A sequence of legal designs has costs converging to L exactly when its ratios converge to (0,1).

The scalar inverse-cost identity separates the fixed-y limit from the extra cost at x > 0. The excess over L is at least L times the sum of three times the outer shortfall and three quarters of the inner ratio. This controls both coordinates for every legal design. The scalar expression is continuous at (0,1), so legal designs approaching that boundary realize the limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterOnlyInfimum.weighted_outer_only_infimum`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
