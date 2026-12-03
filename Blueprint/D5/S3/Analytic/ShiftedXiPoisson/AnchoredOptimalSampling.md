# Chebyshev extrema minimize the leading noise amplification

## Abstract

The optimal ratios for shrinking anchored Nyman samples

**Theorem 1.1 (Minimum amplification and all optimal depth sets).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.optimal_inverse_amplification`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.optimal_inverse_amplification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Write M for the fixed multiplicity bound, at least two, and a for cos((M − 1)π/M). The M − 1 positive optimal ratios are the shifted Chebyshev extrema (cos(jπ/M) − a)/(1 − a) for j = 0 through M − 2. Together with the anchor at zero, they minimize the leading maximum-norm amplification over all distinct positive ratios at most one. The minimum is binom(M, floor(M/2)) times 2^(M − 1)(1 − a)^M divided by the moment of order M. Every attaining design has exactly this set of positive ratios.

For a degree-at-most-M polynomial with zero linear coefficient, subtract its value at zero and divide by X squared. Lagrange interpolation on the positive sites then recovers the degree-M coefficient. The corresponding weights at the positive sites are the barycentric weights divided by the squares of the depths. The anchor weight balances their sum. The shifted Chebyshev polynomial lies between −1 and 1 and has zero derivative at the anchor, so its leading coefficient bounds every design's full absolute row sum from below.

At the listed extrema the readout values match the alternating signs of the positive-site weights. For the anchor, multiply the polynomial vanishing at the positive nodes by the linear factor that cancels its derivative at zero. Its leading coefficient gives the sign of the anchor weight and supplies equality. Any attaining design must saturate the Chebyshev bound at every positive site, fixing its set of depths.

The result concerns fixed relative depths as their common scale tends to zero, a known finite support bound, and arbitrary signed errors measured in the original coefficient readings.

**Theorem 1.2 (Optimal leading amplification for scale-dependent designs).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.bestAnchoredAmplification_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.bestAnchoredAmplification_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each scale 0 < t ≤ 1, take the infimum of the scaled inverse norm over all distinct positive depth ratios in (0, 1], with the anchor at zero and the support bound fixed. As the scale tends to zero, this infimum converges to the same constant as the optimal fixed design.

The shifted Chebyshev polynomial has zero linear term, so the uniform polynomial lower bound applies to every design at sufficiently small scales, even near collisions. The fixed optimal design supplies the upper limit. The minimizing ratios at positive scales are a separate problem.

**Theorem 1.3 (Optimal ratios at a positive scale for three anchored samples).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.optimal_three_anchored_ratios`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.optimal_three_anchored_ratios` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each fixed 0 < t ≤ 1, the scaled inverse norm attains its minimum over 0 < x < y ≤ 1. Every minimizing design satisfies y = 1 and x > 2/3.

At a fixed ratio x/y, increasing the largest depth to t decreases the exact norm. With y = 1, the cost is continuous in x and diverges at zero and one, giving attainment. The cost decreases up to x = 2/3 and has a strictly negative derivative there, which excludes that entire interval from the set of minimizers.

This is a statement about signed errors in the three original readings with the same absolute error bound. Uniqueness and the exact minimizing ratio within (2/3, 1) remain separate questions.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.bestAnchoredAmplification_tendsto`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.optimal_inverse_amplification`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling.optimal_three_anchored_ratios`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability](AnchoredSamplingStability.md)
