# The finite prime primitive-root range

## Abstract

The finite prime primitive-root range

**Theorem 1.1 (A smaller prime primitive root for every small odd prime).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRange.small_prime_primitiveRoot`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRange.small_prime_primitiveRoot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural p, if 3≤p<3483482 and p is prime, there exists a prime q<p with orderOf (q : ZMod p)=p−1. Consecutive odd-slot certificates cover the entire interval. The prime hypothesis excludes every composite-slot witness; the remaining slot supplies the exact order and the smaller prime witness.

The restriction 3≤p excludes p=2: no prime is strictly below two. The upper endpoint is the exact split used by the analytic large-prime theorem. This finite theorem supplies the small-prime premise of erdos985_of_GRH; it carries no Riemann-hypothesis or Dirichlet L-function assumptions. Every block checks literal input inside the Lean kernel. A list of primes supplied by external software is never used as an unproved coverage assumption.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRange.small_prime_primitiveRoot`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group00](Groups/Group00.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group01](Groups/Group01.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group02](Groups/Group02.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group03](Groups/Group03.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group04](Groups/Group04.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group05](Groups/Group05.md)
