# Positivity near a support point of zero mass

## Abstract

A null interior support point permits a positivity violation at every positive budget.

**Theorem 1.1 (Violation with two zero moments).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointAtomlessPositivity.exists_negativity_of_null_middle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointAtomlessPositivity.exists_negativity_of_null_middle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be a finite measure on the real line and h an integrable, almost-everywhere nonnegative baseline. Suppose the middle of three strictly ordered support points has zero singleton mass. For every positive budget there is a signed density whose ordinary and time-weighted integrals are zero. The density and its product with time are integrable. The integral of its absolute value is at most the budget. The perturbed density is negative on a set of positive measure.

The baseline integral is small on a sufficiently short neighborhood of the middle point. A continuous tent supported there supplies a strict pairing witness from the three support points. If the perturbed density were nonnegative, its pairing would be bounded by the baseline integral on that neighborhood.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointAtomlessPositivity.exists_negativity_of_null_middle`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization](JointMomentLocalization.md)
