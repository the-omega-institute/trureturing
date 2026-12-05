# Logarithmic moments of decimal prefix cells

## Abstract

Two integrals of the decimal prefix indicator give the cutoff-dependent leading mass and its centered logarithmic correction.

**Theorem 1.1 (Mass and centered first moment).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.moments`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put q = 10^(k - 1), alpha = a/q, beta = (a + 1)/q, delta = 1/q, u = max(alpha, min(beta, s)), and B = beta log(beta) - alpha log(alpha). The mass is (delta/9 + u - alpha)/s. The centered first moment is ((delta/9)(log(s) + (10/9) log(10)) - B/9 + u log(s/u) - alpha log(s/alpha))/s. The earlier cells use the geometric sums 1/9 and 10/81. The final cell is clipped at the cutoff.

**Theorem 1.2 (The prime approximation on a union of cells).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.primeCount_approx`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.primeCount_approx` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The effective strict prime-count estimate is applied to both ends of each complete or clipped cell. The sum of square roots of the complete-cell endpoints is controlled by a geometric series. The inclusive endpoint correction contributes at most one.

**Theorem 1.3 (The logarithmic integral on the clipped cells).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.integral_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.integral_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The logarithmic integral is truncated below 2. Its differences across complete and clipped cells add up to the integral of the prefix indicator divided by log(t) from 2 to the cutoff.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.integral_eq_sum`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.moments`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments.primeCount_approx`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts](DecimalPrefixCounts.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments](DigitMoments.md)
