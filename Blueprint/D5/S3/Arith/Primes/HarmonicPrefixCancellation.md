# Local harmonic cancellation

## Abstract

A base-p prefix detects prime-power cancellation in harmonic fractions.

Research 16 asks about simultaneous cancellation. The test here handles one prime at a time.

**Theorem 1.1 (Prefix valuation).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.prefixVal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.prefixVal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime p and positive b, the denominator valuation is below b exactly when p divides the numerator at the index divided by the bth power of p, rounded down. Separating the indices divisible by that power leaves an error of p-adic norm less than one.

**Theorem 1.2 (A common denominator).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.harmonic_den_dvd_lcmUpto`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.harmonic_den_dvd_lcmUpto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induct on the index. Each new reciprocal has denominator dividing the new least common multiple, as does the old sum.

**Definition 1.3 (Clearing multiplier).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.commonFactor`

*Formalization.* `D5/S3/Arith/Primes/HarmonicPrefixCancellation.commonFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the least common multiple by the reduced harmonic denominator.

**Definition 1.4 (Harmonic common divisor).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G`

*Formalization.* `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the gcd of the absolute cleared numerator and the least common multiple.

**Theorem 1.5 (Exact division).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.commonFactor_mul_den`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.commonFactor_mul_den` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication by the denominator restores the least common multiple because the division is exact.

**Theorem 1.6 (Clearing the fraction).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.cleared_value`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.cleared_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multiplier times the signed reduced numerator equals the least common multiple times the harmonic number.

**Theorem 1.7 (Cancellation).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_eq_commonFactor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_eq_commonFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coprimality of the reduced numerator and denominator leaves exactly the clearing multiplier in the gcd.

**Theorem 1.8 (Product identity).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_mul_den`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_mul_den` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common divisor times the reduced denominator equals the least common multiple.

**Theorem 1.9 (Nonvanishing).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common divisor cannot vanish since the least common multiple is nonzero.

**Theorem 1.10 (Splitting the prime exponent).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exponents in the common divisor and the reduced denominator sum to the integer logarithm of the index to base p.

**Theorem 1.11 (The local test).**

Lean statement: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_local_criterion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_local_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive r the rth power of p divides the common divisor exactly when r is at most the integer logarithm a and the harmonic numerator at the index divided by p to the power a minus r plus one, rounded down, is divisible by p. Apply the prefix valuation test to the exponent split.

## References

- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_eq_commonFactor`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_factorization`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_local_criterion`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_mul_den`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.G_ne_zero`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.cleared_value`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.commonFactor`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.commonFactor_mul_den`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.harmonic_den_dvd_lcmUpto`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicPrefixCancellation.prefixVal`
