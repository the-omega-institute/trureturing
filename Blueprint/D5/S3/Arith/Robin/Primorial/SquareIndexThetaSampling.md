# Chebyshev estimates from square-index primes

## Abstract

A one-sided Chebyshev theta bound along the primes of square index controls the corresponding global sign of the Chebyshev psi error.

**Definition 1.1 (Prime at a square index).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.squareIndexPrime`

*Formalization.* `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.squareIndexPrime` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive j, squareIndexPrime(j) is the prime of rank j², counting the first prime at rank one.

**Theorem 1.2 (Prime count at a sampled prime).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.primeCounting_squareIndexPrime`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.primeCounting_squareIndexPrime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive j, the prime counting function at the prime of rank j² equals j².

**Theorem 1.3 (Positive error at the preceding sampled prime).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.theta_signed_error_le_preceding_squareIndex`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.theta_signed_error_le_preceding_squareIndex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Moving a natural cutoff backwards to the preceding square-index prime preserves the positive signed error up to the sum of the omitted prime logarithms. There are at most twice the square root of the prime count such logarithms.

**Theorem 1.4 (Negative error at the following sampled prime).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.theta_signed_error_le_following_squareIndex`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.theta_signed_error_le_following_squareIndex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a negative signed error move forward to the next sample. Once the count at twice the cutoff has reached that rank, the loss is at most the rank gap times log of twice the cutoff.

**Theorem 1.5 (The following sample is reached within a factor of two).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.eventually_following_squareIndex_reached`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.eventually_following_squareIndex_reached` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unconditional theta asymptotic gives a dyadic increment large enough to contain the next square rank for all sufficiently large cutoffs.

**Definition 1.6 (One-sided sampled theta bound).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.SampledThetaBound`

*Formalization.* `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.SampledThetaBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a fixed sign, the corresponding signed theta error is eventually bounded by a nonnegative constant times the square root of the sampled prime times the square of its logarithm.

**Theorem 1.7 (The sampled primes tend to infinity).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.squareIndexPrime_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.squareIndexPrime_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nth-prime lower bound and the growth of the square ranks give the limit.

**Definition 1.8 (Square-root logarithmic scale).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.thetaScale`

*Formalization.* `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.thetaScale` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The comparison scale at x is sqrt(x) times log(x) squared.

**Theorem 1.9 (Transfer to natural cutoffs).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.sampledThetaBound_natural`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.sampledThetaBound_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either fixed sign, the preceding and following sample estimates extend the sampled bound to all sufficiently large natural cutoffs with the same order of growth.

**Theorem 1.10 (Transfer to real Chebyshev psi cutoffs).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.sampledThetaBound_realPsi`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.sampledThetaBound_realPsi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Flooring the cutoff and estimating the contribution of higher prime powers extends the one-sided natural theta bound to the corresponding real psi bound.

## References

- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.SampledThetaBound`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.eventually_following_squareIndex_reached`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.primeCounting_squareIndexPrime`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.sampledThetaBound_natural`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.sampledThetaBound_realPsi`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.squareIndexPrime`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.squareIndexPrime_tendsto`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.thetaScale`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.theta_signed_error_le_following_squareIndex`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.theta_signed_error_le_preceding_squareIndex`
- Dependency: [D5/S3/Arith/Robin/EulerLayerRootCorrection](../EulerLayerRootCorrection.md)
