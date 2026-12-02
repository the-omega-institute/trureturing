# Barbiero’s Frank copula non-inflation conjecture

## Abstract

Sixteen consecutive ordinal scores strictly increase the Pearson correlation of a Frank law.

**Definition 1.1 (The universal magnitude bound).**

Lean statement: `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.claim`

*Formalization.* `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.claim` (`✓ std3`).

*Citation.* Alessandro Barbiero (2026). *The Frank copula as a latent model for ordinal variables: dependence structure, correlation attenuation, and statistical inference*. DOI: [10.1007/s11634-026-00709-1](https://doi.org/10.1007/s11634-026-00709-1). URL: <https://doi.org/10.1007/s11634-026-00709-1>.

*Commentary.*

Take any real Frank parameter and a probability measure on the coordinate plane with uniform marginals on [0,1] and the source Frank joint CDF. At parameter zero the CDF is the product. On each margin choose a nonempty finite set of indices with strictly increasing thresholds between zero and one. The score is one plus the number of thresholds strictly below the coordinate. This agrees almost surely with the source’s convention at equality.

The conjecture compares absolute population Pearson correlations. Each denominator is the product of the standard deviations of the relevant scores or coordinates. The uniform latent coordinates have Pearson correlation equal to the copula’s Spearman rho.

**Theorem 1.2 (A sixteen-category refutation).**

Lean statement: `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/barbiero-2026-frank-copula-non-inflation` (refuted) by `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barbiero-2026-frank-copula-non-inflation","declaration_gid":"D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alessandro Barbiero (2026). *The Frank copula as a latent model for ordinal variables: dependence structure, correlation attenuation, and statistical inference*. DOI: [10.1007/s11634-026-00709-1](https://doi.org/10.1007/s11634-026-00709-1). URL: <https://doi.org/10.1007/s11634-026-00709-1>.

*Commentary.*

Use T = 20 log 2 and fifteen thresholds on each coordinate. Their numerators over 20 are 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 and 18. Integrating the positive mixed density over lower rectangles gives the Frank CDF, and the upper edges give uniform margins.

The indicators of lower threshold events have covariance C(s,t) − st on opposite margins and min(s,t) − st on the same margin. Summing those covariances gives the ordinal covariance and the two variances 537/20. At the witness thresholds, the exponential values are dyadic. A twelve-term logarithm enclosure and rational rounding bound the ordinal correlation below by 9194/10000, strictly.

Fubini identifies the latent covariance with the integral of the joint CDF minus one quarter. The uniform variance is one twelfth. The scaled CDF integral equals a combination of the first two Debye moments. Thirty-two exponential modes with explicit remainder bounds give a positive latent correlation strictly less than 919/1000. The registered gap against its absolute value is greater than 1/2500.

## References

- Truth anchor: `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.claim`
- Truth anchor: `D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation.result`
- Dependency: [D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral](DebyeIntegral.md)
