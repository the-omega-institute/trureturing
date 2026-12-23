# Coalescing sampling depths

## Abstract

The infimum with only anchor uncertainty

**Theorem 1.1 (Exact infimum and limiting collision depth).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedAnchorOnlyInfimum.weighted_anchor_only_infimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedAnchorOnlyInfimum.weighted_anchor_only_infimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a scale 0 < t ≤ 1 and anchor tolerance α > 0. With both other tolerances zero, put u = min(3/4, 1 − √(1 − t)). The original cost has infimum t³α(4 − 3u + 2u²)/(2u³(1 − u)) over 0 < x < y ≤ 1. Every legal pair has strictly higher cost. The costs of a legal sequence tend to the infimum exactly when both physical depths tend to min(t,15/16).

At each transformed mean depth, the cost excess over its diagonal value controls the squared node separation. A derivative bound on the diagonal cost also controls the squared distance from u. Together the estimates force both depths to converge. The rational anchor-only cost is continuous at the limiting diagonal pair, which gives the converse and a legal approximating sequence.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedAnchorOnlyInfimum.weighted_anchor_only_infimum`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
