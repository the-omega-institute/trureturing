# The anchored three-reading Nyman optimum

## Abstract

The weighted outer-depth transition

**Theorem 1.1 (The unique design and its outer depth under a scale cap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition.weighted_outer_unique_transition`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition.weighted_outer_unique_transition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the original error box with α, γ ≥ 0 and β > 0, there is exactly one optimal pair 0 < x < y ≤ 1 for every scale 0 < t ≤ 1. Write v* for the outer depth in the scale-one design. The actual outer depth at scale t is ty = min(t, v*). The earlier boundary results give v* = 1 if α ≤ γ and 1/2 ≤ v* < 1 if γ < α. The formula determines the transition in terms of the unit-scale optimizer, whose value still needs to be found.

Write the actual positive depths as a(2 − a) and b(2 − b), with 0 < a < b ≤ 1. The node difference becomes (b − a)(2 − a − b). The middle reconstruction row gives an exact positive sum after dividing the weighted cost by t³. Each positive quotient has convex logarithm before multiplication by its tolerance. The inner-tolerance term is strictly convex because its reciprocal factors a and b − a distinguish the two coordinates. For the mixed anchor numerator, its logarithm is the increasing convex function log(8/3 + r²) on the range of an affine Euclidean norm r.

The cap confines the transformed design to a nested triangle. When the scale-one optimizer is feasible, uniqueness keeps the same design. Otherwise any design strictly below the cap can move toward that optimizer until its outer coordinate reaches the cap, decreasing the cost by strict convexity.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition.weighted_outer_unique_transition`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](AnchoredSamplingWeightedOuter.md)
