# Finite harmonic numerator certificates

## Abstract

The largest exponents of three and five in harmonic cancellation are three and two.

The local prefix criterion in Research 16 turns two finite numerator checks into sharp global bounds.

**Definition 1.1 (Recursive harmonic sum).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.H`

*Formalization.* `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.H` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Start with zero and add the reciprocal of each successive positive index.

**Theorem 1.2 (Agreement with the harmonic number).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.H_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.H_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction identifies the recursive rational computation with the harmonic number.

**Theorem 1.3 (Removing the last digit).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.zero_parent`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.zero_parent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a prime divides the numerator it cannot divide the reduced denominator. The prefix valuation test at exponent one therefore preserves numerator divisibility on dividing the index by that prime and rounding down.

**Theorem 1.4 (A finite check proves the full classification).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.finite_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.finite_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Check a proposed set of indices below a cutoff that contains the set and all its children. Any larger positive hit has a strictly smaller parent in the set by strong induction. The child bound then contradicts the cutoff.

**Theorem 1.5 (Numerator hits at three).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.numerator_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.numerator_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The indices are exactly 0, 2, 7 and 22. The largest child is 68, so checking indices below 69 suffices.

**Theorem 1.6 (Numerator hits at five).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.numerator_five`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.numerator_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The indices are exactly 0, 4, 20 and 24. The largest child is 124, so checking indices below 125 suffices.

**Theorem 1.7 (Denominator valuation at three).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.denominator_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.denominator_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive b the valuation is below b exactly when removing b ternary digits gives one of the four numerator hits at three.

**Theorem 1.8 (Denominator valuation at five).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.denominator_five`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.denominator_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive b the valuation is below b exactly when removing b base-five digits gives one of the four numerator hits at five.

**Theorem 1.9 (A lower bound on prefix size).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.cancellation_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.cancellation_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive cancellation exponent r requires a numerator hit of at least the prime raised to r minus one. A smaller upper bound on all hits rules this out.

**Theorem 1.10 (Fourth powers of three).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.no_eighty_one`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.no_eighty_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest numerator hit at three is 22, below 27. Thus 81 never divides the harmonic common divisor.

**Theorem 1.11 (Cubes of five).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.no_one_twenty_five`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.no_one_twenty_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest numerator hit at five is 24, below 25. Thus 125 never divides the harmonic common divisor.

**Theorem 1.12 (Sharpness at three).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.reaches_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.reaches_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index 66 gives prefix 22, so the common divisor is divisible by 27.

**Theorem 1.13 (Sharpness at five).**

Lean statement: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.reaches_five`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.reaches_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index 100 gives prefix 20, so the common divisor is divisible by 25.

## References

- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.H`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.H_eq`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.cancellation_bound`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.denominator_five`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.denominator_three`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.finite_certificate`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.no_eighty_one`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.no_one_twenty_five`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.numerator_five`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.numerator_three`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.reaches_five`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.reaches_three`
- Truth anchor: `D5/S3/Arith/Primes/HarmonicNumeratorCertificates.zero_parent`
- Dependency: [D5/S3/Arith/Primes/HarmonicPrefixCancellation](HarmonicPrefixCancellation.md)
