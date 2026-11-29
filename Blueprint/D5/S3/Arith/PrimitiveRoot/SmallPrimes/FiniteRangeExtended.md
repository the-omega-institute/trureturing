# The finite prime primitive-root range

## Abstract

The finite prime primitive-root range

**Theorem 1.1 (A smaller prime primitive root for every small odd prime).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRangeExtended.small_prime_primitiveRoot_extended`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRangeExtended.small_prime_primitiveRoot_extended` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural p, if 3≤p<5000000 and p is prime, there exists a prime q<p with orderOf (q : ZMod p)=p−1. Consecutive odd-slot certificates cover the entire interval. The prime hypothesis excludes every composite-slot witness; the remaining slot supplies the exact order and the smaller prime witness.

The restriction 3≤p excludes p=2: no prime is strictly below two. The upper endpoint is the split used by the unconditional principal-term large-prime theorem. This finite theorem supplies the small-prime premise of erdos985_of_GRH; it carries no Riemann-hypothesis or Dirichlet L-function assumptions. Every block checks literal input inside the Lean kernel. A list of primes supplied by external software is never used as an unproved coverage assumption.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRangeExtended.small_prime_primitiveRoot_extended`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRange](FiniteRange.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group06](Groups/Group06.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group07](Groups/Group07.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group08](Groups/Group08.md)
