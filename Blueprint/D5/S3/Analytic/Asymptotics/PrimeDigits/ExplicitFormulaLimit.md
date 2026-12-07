# First-order inclusive prime-digit limit

## Abstract

First-order inclusive prime-digit limit

**Theorem 1.1 (Prime coefficient for every decimal leading digit).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/ExplicitFormulaLimit.primeLeading_complete_decade_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/ExplicitFormulaLimit.primeLeading_complete_decade_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each decimal digit from 1 through 9, use the inclusive prime counts at 10^K. The ratio of the digit count to the total, centered by 1/9 and multiplied by K, tends to -M_d/log(10).

The prime-counting estimate from the frozen integrated von Mangoldt formula transfers to the digit count by summing endpoint errors on the digit intervals. The frozen riemannHypothesis in D5.S3.Zeros.GRH supplies the critical-line bound used in that estimate. Decimal scaling and the exact centered logarithmic moment determine the first-order term in the reciprocal-log expansion. Normalizing by the total count gives the stated ratio.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/ExplicitFormulaLimit.primeLeading_complete_decade_limit`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments](CompleteDecadeMoments.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts](DigitCounts.md)
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion](IntegralExpansion.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants](../../../Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants.md)
