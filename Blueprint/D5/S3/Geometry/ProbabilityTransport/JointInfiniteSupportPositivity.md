# Positivity on infinite support

## Abstract

A finite measure with infinite support has no positive automatic positivity budget.

**Theorem 1.1 (Violation at every positive budget).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointInfiniteSupportPositivity.exists_negativity_of_infinite_support`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointInfiniteSupportPositivity.exists_negativity_of_infinite_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be a finite measure on the real line with infinite support. Let h be an integrable, almost-everywhere nonnegative baseline. Every positive budget admits a signed perturbation whose ordinary and time-weighted integrals vanish. The perturbation and its product with time are integrable, and the integral of its absolute value is at most the budget. The perturbed density is negative on a set of positive measure.

Choose finitely many support sites. Keep the two extreme chosen sites and put disjoint balls around the remaining sites. With enough sites the integrability of h forces a ball whose baseline integral is below one quarter of the budget. A continuous negative tent on that ball gives a strict pairing that exceeds the bound imposed by nonnegativity.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointInfiniteSupportPositivity.exists_negativity_of_infinite_support`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization](JointMomentLocalization.md)
