# Certify the inner and outer physical depths

## Abstract

Certify a weighted trial design from both partial derivatives

**Theorem 1.1 (Joint physical depth errors from the two trial partial derivatives).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTrialGradient.weighted_trial_gradient_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTrialGradient.weighted_trial_gradient_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume alpha > gamma >= 0 and beta > 0. At the attained scale-one stationary pair, the inner depth minimizes its slice and the outer partial derivative vanishes. For any legal trial pair in 0 < a < b < 1, let ra and rb bound the absolute partial derivatives at that same pair. Each physical depth error is at most 64 times the square root of ra squared plus rb squared, divided by 81 beta.

Retaining the quadratic contributions from a and b-a gives convexity of the log inner-weight term after subtracting one quarter of the sum of both coordinate squares. The positive floor transfers the bound to the cost. Along the segment from the stationary point to the trial, convexity orders the endpoint derivatives after the quadratic subtraction. Cauchy–Schwarz gives the distance estimate in transformed coordinates. The physical depth map is two-Lipschitz.

For inexact evaluation, supply certified bounds for the two partials at the chosen legal pair.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTrialGradient.weighted_trial_gradient_certificate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual](WeightedOuterResidual.md)
