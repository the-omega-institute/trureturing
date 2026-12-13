# Recovering primes from a reciprocal sum

## Abstract

A sum of reciprocals of distinct primes determines the primes.

In the two-prime extension count of Research 16, each exceptional prime contributes its reciprocal to the leading coefficient. This arithmetic argument recovers a finite exceptional set from that coefficient independently of the counting estimate.

**Theorem 1.1 (The reduced denominator).**

Lean statement: `D5/S3/Arith/Primes/PrimeReciprocalRecovery.reciprocal_sum_den`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/PrimeReciprocalRecovery.reciprocal_sum_den` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite set of primes the reduced denominator of the sum of their reciprocals is their product. The empty sum has denominator one. At each insertion the new prime is coprime to the old product. The denominator of the sum divides the product of the two denominators. Subtracting each summand in turn and using coprimality shows that both denominators divide the new denominator, proving equality.

**Theorem 1.2 (Unique recovery).**

Lean statement: `D5/S3/Arith/Primes/PrimeReciprocalRecovery.reciprocal_sum_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/PrimeReciprocalRecovery.reciprocal_sum_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two finite sets of primes with equal reciprocal sums coincide. Equality of denominators gives equality of the products. Taking the set of prime factors of each product recovers the two original sets.

## References

- Truth anchor: `D5/S3/Arith/Primes/PrimeReciprocalRecovery.reciprocal_sum_den`
- Truth anchor: `D5/S3/Arith/Primes/PrimeReciprocalRecovery.reciprocal_sum_injective`
