# Centered logarithmic moment of complete decimal decades

## Abstract

Centered logarithmic moment of complete decimal decades

**Definition 1.1 (Centered logarithmic moment per unit length).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments.centeredLogCoefficient`

*Formalization.* `D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments.centeredLogCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient M_d is the difference of (d+1) log(d+1) and d log(d), less (10/9) log(10), all divided by 9.

**Theorem 1.2 (Exact centered mass and logarithmic moment).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments.centered_complete_decade_log_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments.centered_complete_decade_log_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each digit from 1 through 9 and each natural K, the integral of the digit indicator minus 1/9 over the half-open prefix from 1 to 10^K vanishes. Its integral against log(t) equals (10^K - 1) M_d.

The digit interval in decade j has length 10^j, one ninth of the decade length, so centering cancels the constant part of log(t) under decimal scaling. Evaluating the primitive t log(t) - t in each decade and summing gives the formula.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments.centeredLogCoefficient`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments.centered_complete_decade_log_moment`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry](DigitGeometry.md)
