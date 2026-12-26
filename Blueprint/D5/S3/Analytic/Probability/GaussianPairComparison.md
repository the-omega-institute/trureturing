# Gaussian expectation bounds under block exchange

## Abstract

Expectation comparisons for block-swap invariant observables under centered product Gaussian densities.

**Definition 1.1 (Paired Gaussian density).**

Lean statement: `D5/S3/Analytic/Probability/GaussianPairComparison.density`

*Formalization.* `D5/S3/Analytic/Probability/GaussianPairComparison.density` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two blocks each have d coordinates. The coordinates are independent and centered. Within each block the variance is constant and positive in the comparisons below.

**Theorem 1.2 (Positive-scale invariant observables).**

Lean statement: `D5/S3/Analytic/Probability/GaussianPairComparison.scale_swap_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/GaussianPairComparison.scale_swap_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive block variances a and b, let m be their harmonic mean. Let the observable be integrable against the unit-variance reference and nonnegative almost everywhere. Assume block-swap invariance almost everywhere and invariance almost everywhere for each positive scaling. Reference integrability makes the mean finite, and positivity allows the pointwise density comparisons to be integrated. Its expectation is at least the isotropic expectation times (m/√(ab))^d, and at most the isotropic expectation times the average of (a/√(ab))^d and (b/√(ab))^d.

The geometric mean of the two swapped densities is proportional to the common-variance density at m. The sum of the two swapped densities is bounded by the sum of the scaled common-variance densities at a and b. This follows from the matching order of the two block exponential factors. Common positive scaling makes all three isotropic expectations agree.

**Theorem 1.3 (Mixed second moment of likelihood ratios).**

Lean statement: `D5/S3/Analytic/Probability/GaussianPairComparison.mixed_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/GaussianPairComparison.mixed_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For signed parameters r and s of absolute value less than one, use paired variances 1+r, 1−r and 1+s, 1−s. Multiplying the densities and dividing by the unit-variance reference gives a normalized Gaussian product times (1−rs)^(−d). The two new variances are (1+r)(1+s)/(1−rs) and (1−r)(1−s)/(1−rs).

**Theorem 1.4 (Bound without a scaling hypothesis).**

Lean statement: `D5/S3/Analytic/Probability/GaussianPairComparison.swap_covariance_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/GaussianPairComparison.swap_covariance_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a signed parameter r with |r| < 1 and paired variances 1+r, 1−r, take a square-integrable observable under the isotropic reference whose block-swap invariance holds almost everywhere. Square integrability allows the Cauchy–Schwarz comparison. The squared change of expectation is bounded by the product of the observable's reference variance and the variance of the averaged likelihood ratio.

Average the likelihood ratios at r and −r. The mixed second moment gives its variance as the average of (1−r²)^(−d) and (1+r²)^(−d), minus one. For an observable taking values in [0,1] almost everywhere, Bhatia–Davis bounds its variance by its isotropic mean times one minus that mean.

## References

- Truth anchor: `D5/S3/Analytic/Probability/GaussianPairComparison.density`
- Truth anchor: `D5/S3/Analytic/Probability/GaussianPairComparison.mixed_integral`
- Truth anchor: `D5/S3/Analytic/Probability/GaussianPairComparison.scale_swap_bounds`
- Truth anchor: `D5/S3/Analytic/Probability/GaussianPairComparison.swap_covariance_bound`
