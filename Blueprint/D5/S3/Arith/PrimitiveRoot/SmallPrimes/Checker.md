# Kernel certificates for small prime primitive roots

## Abstract

Kernel certificates for small prime primitive roots

**Theorem 1.1 (Soundness of a primitive-root slot).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful checkPrime certificate supplies a prime q below p whose multiplicative order in ZMod p is exactly p−1. Primality of q and its factors follows by induction on shared finite certificate trees. No primality assumption on p is needed for this order statement.

Repeated division ending at one proves that every prime divisor of p−1 occurs among the supplied prime factors. Modular repeated squaring computes a returning power and excludes the exponent (p−1)/l for every such factor l. Mathlib orderOf_eq_of_pow_and_pow_div_prime then gives the exact order. The modular exponentiation recursion is structural; its residual branch preserves exactness even when fuel is exhausted. The supplied literals are checked inside Lean; their external generator and transport files are outside the proof boundary.

**Theorem 1.2 (Concatenation preserves certified coverage).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Kernel.checkBlock_append`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Kernel.checkBlock_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A checked block of n slots starting at start concatenates with a checked block of m slots starting at start+2n to give a checked block of n+m slots. Both lengths and the second block's precise offset are retained. Shared sub-block proofs therefore establish the full literal block without repeating their kernel computation.

**Theorem 1.3 (Checked coverage at an absolute slot).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.block_at`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.block_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If start=base+2*off and off<=k<off+count, block soundness at k-off gives a smaller prime primitive root of base+2*k. All nine consecutive groups use this common index transport.

**Theorem 1.4 (Coverage of every checked odd slot).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkBlock_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkBlock_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If checkBlock start count rows succeeds, then every prime at start+2k for k<count has a smaller prime primitive root. The checker verifies the list length as well as every consecutive slot. A composite slot contains a divisor strictly between one and the slot value, so primality excludes that alternative. A prime slot applies the preceding order theorem. Consequently neither a missing suffix nor an empty list can certify a positive-length interval.

The independent obligation is the finite premise of Erdős #985: every prime between three and 5000000 has a smaller prime primitive root. Literal block-success theorems are checking-success proofs, and their conclusions are consumed by the finite-range theorem, which is in turn consumed by erdos985_of_GRH. They are checker instances, rather than independent positive enumeration claims.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.block_at`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkBlock_sound`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.checkPrime_sound`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Kernel.checkBlock_append`
