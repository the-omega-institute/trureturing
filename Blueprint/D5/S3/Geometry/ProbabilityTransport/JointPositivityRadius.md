# Budgets that preserve positivity on a finite carrier

## Abstract

Exact coordinate bounds for automatic positivity with two conserved moments.

**Theorem 1.1 (Coordinate depletion and positivity).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointPositivityRadius.automatic_positivity_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointPositivityRadius.automatic_positivity_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let h be a baseline on a finite set of real sites and let rho be a nonnegative budget. Every signed perturbation u with both its ordinary sum and its time-weighted sum zero and absolute sum at most rho satisfies h + u nonnegative on the sites exactly when each h(i) covers rho times the site's depletion coefficient.

With fewer than three sites the coefficient is zero. An interior site has coefficient one half. At an extreme site the coefficient is half the span of the other sites divided by the full span. The finite three-point theorem computes the largest depletion by pairing the error with the negative indicator of that site.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointPositivityRadius.automatic_positivity_iff`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss](JointMomentTripleLoss.md)
