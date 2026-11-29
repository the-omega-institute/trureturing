# Frank copula Debye integrals

## Abstract

The Frank logarithm over a square is expressed and bounded using Debye moments.

**Theorem 1.1 (The scaled Frank integral).**

Lean statement: `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.H_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.H_eq` (`✓ std3`). ∎

*Citation.* Christian Genest (1987). *Frank's family of bivariate distributions*. DOI: [10.1093/biomet/74.3.549](https://doi.org/10.1093/biomet/74.3.549). URL: <https://doi.org/10.1093/biomet/74.3.549>.

*Commentary.*

For positive t, write w(x) = 1 − exp(−x) and L(t,x,y) = −log(1 − w(x)w(y)/w(t)). The integral of L over the square [0,t]² equals t³/3 − t S(t) + 2 T(t), where S and T are the integrals over [0,t] of x/(exp(x) − 1) and x²/(exp(x) − 1). The proof uses the parameter derivative and Fubini on a bounded three-variable kernel. It adapts Marcus Rockel’s FrankRho.H_eq from Corrram/copula at fe53ea2f3e6af41da8541e7d0aa2edc38ed0dcc8 under Apache-2.0.

**Theorem 1.2 (Thirty-two modes and the remainder).**

Lean statement: `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.finite_debye`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.finite_debye` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Christian Genest (1987). *Frank's family of bivariate distributions*. DOI: [10.1093/biomet/74.3.549](https://doi.org/10.1093/biomet/74.3.549). URL: <https://doi.org/10.1093/biomet/74.3.549>.

*Commentary.*

For positive t, t S(t) − 2 T(t) is at least t times the sum of the first thirty-two reciprocal squares plus t/33, minus four times the sum of the first thirty-two reciprocal cubes and 4/(2·32²). A finite geometric expansion isolates the remainder in both integrals. The first exponential correction dominates the endpoint loss in the lower estimate.

**Theorem 1.3 (A positive Debye correlation).**

Lean statement: `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.positive_debye`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.positive_debye` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Christian Genest (1987). *Frank's family of bivariate distributions*. DOI: [10.1093/biomet/74.3.549](https://doi.org/10.1093/biomet/74.3.549). URL: <https://doi.org/10.1093/biomet/74.3.549>.

*Commentary.*

For t greater than twelve, the expression 1 − 12(t S(t) − 2 T(t))/t³ is positive. The first integrand is bounded above by one, and the second is nonnegative on the integration interval.

## References

- Truth anchor: `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.H_eq`
- Truth anchor: `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.finite_debye`
- Truth anchor: `D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral.positive_debye`
