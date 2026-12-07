# Affine calibration on a rank-two support

## Abstract

The best single-copy affine calibration of a quadratic population budget and its probability range.

**Theorem 1.1 (The unique affine minimax fit).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration.classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration.classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a linear map between real inner-product spaces. Assume that the squared norm of A u on unit vectors has lower and upper bounds lo and hi and attains both. Its midpoint constant approximates the squared norm with error at most (hi−lo)/2 everywhere on the unit sphere. Every affine fit whose error is at most e has e at least (hi−lo)/2. At equality its intercept is the midpoint and its linear part vanishes.

The two antipodal extreme pairs bound the error and fix the best intercept. Small paired perturbations along a tangent direction force the remaining linear functional to vanish. Applied to a compressed population map, the known affine part of the budget is added back after solving the quadratic approximation.

**Theorem 1.2 (Eight-slot probability bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration.eight_slot_effect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration.eight_slot_effect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p and s be probability vectors on at most eight slots with p_i+s_i≤1 in each slot, and let lambda be the sum of squared coordinate differences divided by four. If lambda/2≤c≤(lambda+p·s)/2, then 1−||p||²+lambda−c lies in [0,1]. The upper bound follows by applying Cauchy on each set obtained by deleting a slot, and summing with the s weights.

In the rank-two calibration, p and s are the probabilities of antipodal pure states and c is the Rayleigh midpoint. The experiment constructs a nonconstant binary implementation and a nine-slot example where the unrestricted optimal affine fit exceeds one.

Exact matrix replay https://github.com/the-omega-institute/trureturing-experiments/blob/9ff0a8646e448ecf835e8fd043545ae9ace978c8/experiments/quantum-geometry/world-operator-curvature-ensemble/README.md#best-single-copy-calibration-on-a-rank-two-support

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration.classification`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration.eight_slot_effect`
