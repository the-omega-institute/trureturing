# Certify the error in a trial outer depth

## Abstract

A derivative residual bound for the weighted outer sampling threshold

**Theorem 1.1 (Uniform slope and physical threshold error).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual.weighted_outer_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual.weighted_outer_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For anchor weight alpha, inner weight beta and outer weight gamma with alpha > gamma >= 0 and beta > 0, let F be the scale-one transformed cost. For each b in (0, 1), take X(b) to be the attained inner minimum on (0, b). Write G(b) for the outer partial derivative of F at (X(b), b) and bStar for its zero in (0, 1).

For any 0 < b1 < b2 < 1, G(b2) - G(b1) is at least (27 beta / 8)(b2 - b1). Thus the transformed threshold error at b is at most 8 |G(b)| / (27 beta) and the physical threshold error under the depth map b(2-b) is at most 16 |G(b)| / (27 beta).

The inner-weight summand is at least 81 beta / 16, and its logarithm remains convex after subtracting b squared divided by three. The exponential tangent bound transfers this to convexity of F after subtracting (27 beta / 16) times b squared. At the two endpoints of the segment joining the slice minima, the inner partial derivatives vanish. Comparing the resulting endpoint derivatives of the convex segment restriction gives the slope bound.

The error bound uses the derivative at an attained inner minimum. A numerical evaluation must supply an error bound for its value of G. The optimal uniform coefficient is open.

**Theorem 1.2 (Joint physical depth errors from the two trial partial derivatives).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual.weighted_trial_gradient_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual.weighted_trial_gradient_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume alpha > gamma >= 0 and beta > 0. At the attained scale-one stationary pair, the inner depth minimizes its slice and the outer partial derivative vanishes. For any legal trial pair in 0 < a < b < 1, let ra and rb bound the absolute partial derivatives at that same pair. Each physical depth error is at most 64 times the square root of ra squared plus rb squared, divided by 81 beta.

Retaining the quadratic contributions from a and b-a gives convexity of the log inner-weight term after subtracting one quarter of the sum of both coordinate squares. The positive floor transfers the bound to the cost. Along the segment from the stationary point to the trial, convexity orders the endpoint derivatives after the quadratic subtraction. Cauchy–Schwarz gives the distance estimate in transformed coordinates. The physical depth map is two-Lipschitz.

For inexact evaluation, supply certified bounds for the two partials at the chosen legal pair.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual.weighted_outer_residual`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual.weighted_trial_gradient_certificate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterTransitionSign](WeightedOuterTransitionSign.md)
