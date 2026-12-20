# The worst survival threshold at infinite reciprocal mass

## Abstract

Finite positive tails locate the worst signed survival deficit at infinite reciprocal mass.

**Theorem 1.1 (An exact tail crossing locates the largest signed deficit).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival.infinite_weighted_survival_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival.infinite_weighted_survival_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be positive, with P carried by (0,c] and Q carried by [c,∞). The correcting profile h is measurable, integrable and nonnegative. The residual profile g is integrable and may change sign. Their masses agree. The measure with density h(w)/w has infinite mass, while b, the integral of g(w)/w under Q, is positive.

Each positive tail of the weighted measure has finite mass. Continuity from below gives a positive cutoff a whose open tail has mass greater than b. The normalized finite tail has a quantile q in (a,c]. At q, the original open tail has mass at most b and the closed tail has mass at least b. These inequalities allow an atom at q.

For thresholds at or above a, truncation leaves the stop-loss integral unchanged. For 0 ≤ t < a the decrease from t to a is at least (a−t) times the mass of the open tail at a, so adding bt cannot make a threshold below a preferable. The residual is affine on [0,c], which makes q a maximizer of the signed deficit there.

A uniform absolute tolerance over t ≥ 0 is equivalent to bounding the signed deficit at q and the absolute residual on [c,∞). The chord estimate bounds the negative deficit by the error at c.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival.infinite_weighted_survival_threshold`
- Dependency: [D5/S3/Analytic/Probability/CompactConvexOrder](../../Analytic/Probability/CompactConvexOrder.md)
- Dependency: [D5/S3/Analytic/Probability/StrictQuantileCoupling](../../Analytic/Probability/StrictQuantileCoupling.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/SignedSurvivalUniform](SignedSurvivalUniform.md)
