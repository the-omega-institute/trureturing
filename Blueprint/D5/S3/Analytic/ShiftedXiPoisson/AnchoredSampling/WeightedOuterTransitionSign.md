# Locate the outer depth by partial minimization

## Abstract

A scalar sign test for the weighted outer sampling threshold

**Theorem 1.1 (The outer partial derivative at the inner optimum locates the cap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterTransitionSign.weighted_outer_transition_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterTransitionSign.weighted_outer_transition_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix anchor, inner and outer weights alpha, beta and gamma with alpha > gamma >= 0 and beta > 0. In transformed depth coordinates 0 < a < b <= 1, let F(a, b) be the weighted inverse cost at scale one. For every b in (0, 1), the cost on the open inner slice has a unique minimum at X(b).

The outer partial derivative G(b) of F at (X(b), b) is strictly increasing on (0, 1) and has one zero bStar there. The sign is negative below bStar and positive above it. At every legal scale t an optimum of the original weighted inverse cost has physical outer depth min(t, bStar(2-bStar)).

The positive beta term bounds the objective below by 3 beta / (4 a^2 (b-a)). This grows at each endpoint of a fixed inner slice, so minimization reduces to a closed interval. The inner derivative vanishes at each attained minimizer. Strict convexity along the segment between two attained slices strictly orders the outer partial derivatives. The zero is at the interior scale-one solution.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterTransitionSign.weighted_outer_transition_sign`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
