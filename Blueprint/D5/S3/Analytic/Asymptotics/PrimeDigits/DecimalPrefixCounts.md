# Inclusive prime counts for decimal prefixes

## Abstract

Decimal blocks are represented by their width and their integer value. The half-open cells describe the digit condition and give the exact endpoint correction for inclusive counts.

**Theorem 1.1 (Prefix membership and the minimum length).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.hasPrefix_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.hasPrefix_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A decimal block of length k defines intervals with left end a times a power of ten and right end (a + 1) times that same power. The interval condition must be accompanied by the requirement that the integer have at least k digits.

**Theorem 1.2 (The inclusive endpoint correction).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.endpoint_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.endpoint_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each strict cell uses a difference of strict prime counts. The inclusive numerator adds the cutoff atom and subtracts the short primes. A short prime in a cell divides the block value after removal of its trailing zeros. There is at most one such prime, so the two corrections differ by at most one.

**Theorem 1.3 (The denominator for primes of length at least two).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.two_digit_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.two_digit_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real cutoff at least seven, the only primes excluded from the all-primes denominator are 2, 3, 5 and 7.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.endpoint_error`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.hasPrefix_iff`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts.two_digit_denominator`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts](DigitCounts.md)
