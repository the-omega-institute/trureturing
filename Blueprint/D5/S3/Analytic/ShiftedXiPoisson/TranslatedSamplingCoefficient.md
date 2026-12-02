# Singular placements of odd Nyman sampling grids

## Abstract

The leading coefficient classifies singular placements under common translation and first-node motion.

**Theorem 1.1 (Classify fixed-shape translations by the right-endpoint sign).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient.translated_sampling_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient.translated_sampling_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Take an odd support bound M of at least three and M strictly increasing offsets starting at zero. Write b for one minus the last offset, and assume b is positive. A common translation t in (0, b] puts the translated depths in (0, 1]. Let D(t) be the coefficient of degree M minus one in the interpolant of H(r) = (1 + √(1 − r))²/r² at the translated depths.

All barycentric denominators stay fixed under translation. Differentiating the numerator values therefore gives the top interpolation coefficient of H prime. Its interpolation mean value is a derivative of H of order M divided by (M − 1) factorial. The upper bound on that odd derivative gives a slope at most −2M. Endpoint continuity extends the estimate through the last depth one.

The first node contributes a positive pole at the left endpoint. There are M minus one negative factors in its denominator, and the other terms stay finite. Thus D tends to positive infinity at the left. A negative right-endpoint value gives a unique interior zero, a zero value gives a unique endpoint zero, and a positive value leaves every translate regular.

The depth r = 4k/(1 + k)² assigns each k in (0, 1] a depth in (0, 1]. Given a depth r, the unique sampling parameter is k = (1 − √(1 − r))/(1 + √(1 − r)), including k = 1 at depth one. At these parameters, the M exact Nyman coefficient readings identify all real weights supported on multiplicities one through M if and only if D(t) is nonzero. Total mass is unrestricted.

The bound on the slope gives |D(t)| at least 2M times the distance from that zero. This bound concerns the interpolation coefficient. A bound for the inverse map under noisy observations also requires its remaining singular values.

**Theorem 1.2 (Increasing only the first depth strictly lowers the odd-grid coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient.fixed_tail_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient.fixed_tail_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Fix the tail of an odd grid. Choose first depths t and s with 0 < t < s, both below every fixed node, and all depths at most one. Write D for the top interpolation coefficient as a function of the first depth. Then D(s) − D(t) is at most −2(s − t). A prescribed tail therefore admits at most one positive first depth at which the coefficient vanishes.

The difference quotient of the two coefficients is the highest coefficient on the union of the grids, which contains both first depths. Its order is odd. Shift the argument of H slightly to the left at all these fixed nodes. The interpolation mean value formula gives the bound −2 before the shift is removed. Continuity of H at each original node passes the same bound to depth one.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient.fixed_tail_slope`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient.translated_sampling_classification`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples](PositiveMultiplicitySamples.md)
