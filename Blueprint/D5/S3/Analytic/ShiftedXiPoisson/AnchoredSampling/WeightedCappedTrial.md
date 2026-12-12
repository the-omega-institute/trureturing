# Certify physical depths at finite scale

## Abstract

Certify a trial design under the finite-scale outer cap

**Theorem 1.1 (The adjusted gradient and cap slack bound transformed distance and physical depth errors).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial.weighted_capped_trial_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial.weighted_capped_trial_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a scale t strictly between zero and one, nonnegative anchor and outer weights, and a positive inner weight beta. Write c = 1 - sqrt(1 - t) and m = 81 beta / 32. Let b be the transformed outer coordinate of a legal trial. Choose a nonnegative multiplier and an upper bound R for the Euclidean norm of the transformed gradient with that multiplier added to its outer component. The transformed Euclidean distance to the attained minimum is at most (R + sqrt(R squared + 4 m times the multiplier times (c - b))) / (2 m). Each physical depth error is bounded by twice this expression.

The segment to the trial stays in the capped triangle, so the directional derivative at the minimizer is nonnegative. The joint quadratic convexity bound gives a lower bound on the trial directional derivative. The adjusted gradient controls that derivative up to the multiplier times the cap slack. Solve the resulting quadratic inequality and apply the two-Lipschitz physical depth map.

At the cap the slack vanishes even for a positive multiplier. For approximate derivatives, R must enclose the adjusted norm at the same legal trial.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial.weighted_capped_trial_certificate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTrialGradient](WeightedTrialGradient.md)
