# Static support for prime primitive-root certificates

## Abstract

Static support for prime primitive-root certificates

Strong induction justifies every supported reference from earlier rows in the same complete prefix. Composite rows reject supported values, and prime rows supply finite prime certificates.

**Theorem 1.1 (All primes in the complete prefix).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe.prefix_prime_root`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe.prefix_prime_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Primality excludes the proper-divisor alternative. Thus every prime in the checked odd prefix has a smaller prime primitive root.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe.prefix_prime_root`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker](Checker.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportKernel](StaticSupportKernel.md)
