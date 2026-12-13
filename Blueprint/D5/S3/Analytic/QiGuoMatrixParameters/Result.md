# Qi–Guo’s exponential matrix inequality

## Abstract

The exact parameter region in the Qi–Guo exponential matrix inequality.

**Definition 1.1 (Exponential summand).**

Lean statement: `D5/S3/Analytic/QiGuoMatrixParameters/Result.summand`

*Formalization.* `D5/S3/Analytic/QiGuoMatrixParameters/Result.summand` (`✓ std3`).

*Citation.* Feng Qi and Bai-Ni Guo (2021). *From inequalities involving exponential functions and sums to logarithmically complete monotonicity of ratios of gamma functions*. DOI: [10.1016/j.jmaa.2020.124478](https://doi.org/10.1016/j.jmaa.2020.124478). URL: <https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/>.

*Commentary.*

For positive u and x, the summand is u^α / (exp(x/u) − 1).

**Theorem 1.2 (Exact range of α and ρ).**

Lean statement: `D5/S3/Analytic/QiGuoMatrixParameters/Result.result`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/QiGuoMatrixParameters/Result.result` (`✓ std3`). ∎

*Resolves.* `Problems/qi-guo-2021-exponential-matrix-parameters` (proved) by `D5/S3/Analytic/QiGuoMatrixParameters/Result.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"qi-guo-2021-exponential-matrix-parameters","declaration_gid":"D5/S3/Analytic/QiGuoMatrixParameters/Result.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Feng Qi and Bai-Ni Guo (2021). *From inequalities involving exponential functions and sums to logarithmically complete monotonicity of ratios of gamma functions*. DOI: [10.1016/j.jmaa.2020.124478](https://doi.org/10.1016/j.jmaa.2020.124478). URL: <https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/>.

*Commentary.*

The sum over row totals plus the sum over column totals bounds ρ times the sum over entries for every positive rectangular size, every entrywise positive real matrix, and every x > 0 exactly when ρ ≤ 0 or both 0 ≤ α and ρ ≤ 2.

Positivity covers ρ ≤ 0. For α ≥ 0, exponential secant slopes imply that the summand per unit mass is nondecreasing. Applying that bound once to each row and once to each column gives the factor 2.

For α < 0 and ρ > 0, all-ones N × N squares at x = 1 have a ratio bounded by 2(exp(1) − 1)N^α, which tends to zero. A singleton excludes ρ > 2 for α > 0. For α = 0 and ρ > 2, the all-ones 2 × 2 matrix at x = 2 log(ρ/2) has ratio 1 + ρ/2 < ρ.

## References

- Truth anchor: `D5/S3/Analytic/QiGuoMatrixParameters/Result.result`
- Truth anchor: `D5/S3/Analytic/QiGuoMatrixParameters/Result.summand`
