# Curvature and physical depth errors at small caps

## Abstract

Bound the joint curvature as the sampling cap shrinks

**Theorem 1.1 (The cap determines the fifth-power order of the joint curvature).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature.weighted_capped_curvature_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature.weighted_capped_curvature_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a positive cap c at most one, nonnegative anchor and outer weights alpha and gamma, and a positive inner weight beta. A joint modulus m means that subtracting m times half the squared Euclidean norm from the transformed cost gives a convex function on the capped triangle. The modulus 81 beta / (32 c to the fifth power) works. Every such modulus is at most 128 (88 alpha + 256 beta + 16 gamma) / (c to the fifth power).

The factors a and b - a in the denominator are each at most c. Normalizing them by c gives an inverse square curvature bound for their negative logarithms. The positive inner summand has a floor of 81 beta / (16 c cubed). The exponential tangent inequality converts the log curvature and the floor to joint curvature for the summand. The other weighted terms are convex.

For the upper bound, evaluate the convexity inequality at the midpoint of (c / 4, c) and (c / 2, c). The quadratic term's second difference is proportional to c squared, and each endpoint cost is bounded by (88 alpha + 256 beta + 16 gamma) / c cubed. For fixed weights these bounds determine the small-cap power. The best constant remains open.

**Theorem 1.2 (Scaled curvature sharpens the physical depth certificate).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature.weighted_scaled_capped_trial_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature.weighted_scaled_capped_trial_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a scale t in (0, 1], nonnegative anchor and outer weights and a positive inner weight beta. Set c = 1 - sqrt(1 - t) and m = 81 beta / (32 c to the fifth power). At a feasible transformed trial (a, b) with 0 < a < b <= c, choose a nonnegative multiplier lambda. Let R bound the Euclidean norm of the two partial derivatives after adding lambda to the outer partial. Write N = R + sqrt(R squared + 4 m lambda (c - b)). The transformed Euclidean distance to the attained minimum at the same scale is at most N / (2 m). Each physical depth error is at most N / m.

At unit scale the modulus is 81 beta / 32. At the cap the physical error bound is 2 R / m. At scale 3/4 the cap is 1/2 and that bound is 32 times smaller than the bound using the unit-scale modulus with the same R.

With weights (1, 1, 0), take t = 3/4 and the transformed trial (3383422951/10000000000, 1/2). Its original outer ratio is one. The multiplier 5968430041207/10000000000 makes each adjusted partial at most one millionth in absolute value. Exact rational evaluation gives a bound of 1/27000000 for each physical depth error.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature.weighted_capped_curvature_bounds`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature.weighted_scaled_capped_trial_certificate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial](WeightedCappedTrial.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual](WeightedOuterResidual.md)
