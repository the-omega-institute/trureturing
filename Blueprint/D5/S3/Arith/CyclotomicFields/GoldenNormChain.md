# Finite golden norm coefficient chains

## Abstract

GoldenNormChain

**Theorem 1.1 (Prime-field logarithmic coefficient Frobenius).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_mul_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_mul_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite multiset of inverse root values in the prime field, multiplication of the power index by p leaves its signed power sum unchanged.

**Theorem 1.2 (Iterated prime-power chain).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_prime_chain`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_prime_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same signed power sum is constant along every finite iterated prime-power chain.

**Theorem 1.3 (Exact chain sum pairing).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary finite rectangular arrangement of coefficients, pairing with a coordinate that is constant within each chain is exactly pairing with the chain sums.

**Theorem 1.4 (Prime-power logarithmic pairing).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.primeChainPairing`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.primeChainPairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For prime-field inverse root values, the prime-power chain reduction of the logarithmic coefficient pairing is exact.

**Theorem 1.5 (Complete independent-coordinate obstruction).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite chain pairing vanishes for every independent formal test coordinate if and only if each chain sum vanishes. No polynomial realization of all coordinates is claimed here.

**Theorem 1.6 (Actual golden signed refinement in the prime field).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinement`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected conductor-five integer weight refinement identity descends to the prime field.

**Theorem 1.7 (Weighted golden signed refinement).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinementPairing`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinementPairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual signed refinement preserves an arbitrary finite linear pairing with a common weight for each coarse block.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing_zero_iff`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_mul_prime`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_prime_chain`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.primeChainPairing`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinement`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinementPairing`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment](GoldenAnalyticMoment.md)
