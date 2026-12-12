# A linear principal term for the primitive-root sieve

## Abstract

A linear principal term for the primitive-root sieve

**Theorem 1.1 (Uniform signed margins above five million).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional.covering_linear`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional.covering_linear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer x≥5000000 there are covering parameters with positive delta for which the signed error coefficient times (165458/111375)sqrt(x)log(x) is strictly less than delta times 23x/50. SieveThreshold.split_support supplies the support partition. For at most seven factors the reciprocal-tail bound gives K/delta≤4417/100. Exactly eight use the sharper K/delta≤7+20/(610847/1616615). At x=9699690 the certified logarithm bound is 160903/10000 and the square-root lower bound is 15572/5. Further factors use geometric radical growth and monotonicity of log(x)/sqrt(x).

**Theorem 1.2 (A prime primitive root from a principal sum at least 23p/50).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional.exists_prime_primitiveRoot`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional.exists_prime_primitiveRoot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime p≥5000000, suppose the actual principal triangular sum is at least 23p/50 and each nonprincipal character of squarefree order dividing rad(p−1) has absolute real part at most (165458/111375)sqrt(p)log(p). Then some prime q<p has order p−1 modulo p. No Riemann hypothesis occurs in this numeric reduction; the principal estimate and the character estimate are explicit inputs.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional.covering_linear`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional.exists_prime_primitiveRoot`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SieveThresholdExact](SieveThresholdExact.md)
