# Kernel certificates for small prime primitive roots

## Abstract

Kernel certificates for small prime primitive roots

**Theorem 1.1 (Soundness of a primitive-root slot).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful checkPrime certificate supplies a prime q below p whose multiplicative order in ZMod p is exactly p−1. Primality of q and its factors follows by induction on shared finite certificate trees. No primality assumption on p is needed for this order statement.

Repeated division ending at one proves that every prime divisor of p−1 occurs among the supplied prime factors. Modular repeated squaring computes a returning power and excludes the exponent (p−1)/l for every such factor l. Mathlib orderOf_eq_of_pow_and_pow_div_prime then gives the exact order. The modular exponentiation recursion is structural; its residual branch preserves exactness even when fuel is exhausted.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound`
