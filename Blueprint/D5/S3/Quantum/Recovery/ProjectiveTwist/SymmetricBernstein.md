# Nonzero symmetric physical scale residual and its distinct-root bound

## Abstract

Nonzero symmetric physical scale residual and its distinct-root bound.

**Theorem 1.1 (The symmetric residual cannot be identically zero).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1/4<Q<U<1 and nonzero real signal g (more generally the stated ordered-field conditions), set P=Q+1−U. Vanishing at every common scale would force two cleared coefficient expressions to vanish. In the normalized open square obtained from Q and U, the exact rational Bernstein certificate rules out their simultaneous vanishing.

**Theorem 1.2 (The actual symmetric physical residual has at most two distinct compatible scales).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two lanes use the shared literal squared-overlap deficit of DoubleSwapScale. The undivided symmetric residual is a quadratic in the common inverse intensity scale. The existing three-root theorem and the symmetric Bernstein nonvanishing proof show that any three roots coincide in at least one pair under the given overlap and signal conditions.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale](DoubleSwapScale.md)
