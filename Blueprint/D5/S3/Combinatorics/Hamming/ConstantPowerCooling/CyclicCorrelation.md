# Cyclic differences

## Abstract

Testing seven cyclic intersections.

**Theorem 1.1 (A modular dot product).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation.correlation_test`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation.correlation_test` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encode each offset by a power of sixteen and negate the exponent on the second side modulo seven. Multiplication modulo 268435455 wraps exponents at seven. Summing the products over columns therefore records all seven difference multiplicities. When each count is at most fourteen the resulting integer is below the modulus and has no carries. Its digits are all two exactly when the residue is 35791394.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation.correlation_test`
