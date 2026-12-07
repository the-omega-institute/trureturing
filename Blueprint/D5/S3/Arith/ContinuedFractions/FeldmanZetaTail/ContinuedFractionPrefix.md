# Actual continued-fraction coefficients of the Möbius family

## Abstract

The reciprocal-and-floor algorithm computes the initial coefficients of the Möbius family.

**Theorem 1.1 (The head and first three partial quotients).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix.sqrt_mobSq_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix.sqrt_mobSq_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For a natural t ≥ 1 and real x > 1, the regular continued fraction of √mobSq(t, x) begins [0; t, 2t, ⌊x⌋]. In Mathlib, GenContFract.of has head 0 and its stream entries at indices 0, 1, and 2 are the pairs (1, t), (1, 2t), and (1, ⌊x⌋), respectively.

The square root is the positive ratio (1 + 2tx)/(t + (2t² + 1)x). The first three fractional parts are that ratio, x/(1 + 2tx), and 1/x. They all lie strictly between zero and one, so the algorithm reaches x. If x is integral, the algorithm terminates after recording its floor.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix.sqrt_mobSq_prefix`
- Dependency: [D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow](RationalWindow.md)
