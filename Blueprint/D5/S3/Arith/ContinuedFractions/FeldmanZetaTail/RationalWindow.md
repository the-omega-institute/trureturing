# Möbius floor window for Feldman’s continued fraction

## Abstract

Rational bounds determine the floor of Feldman’s third complete quotient.

This window supplies a floor comparison for the continued-fraction target in issue #36631. https://github.com/the-omega-institute/trureturing/issues/36631

**Definition 1.1 (Square of the continued-fraction Möbius map).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow.mobSq`

*Formalization.* `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow.mobSq` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

The map mobSq(t, x) is the square of (1 + 2tx)/(t + (2t² + 1)x). For positive real t and x, the unsquared fraction equals 1/(t + 1/(2t + 1/x)). For positive integer t and real x > 1, its initial digits are 0, t, 2t, with x as the third complete quotient and ⌊x⌋ as the third positive-index digit.

**Theorem 1.2 (Floor throughout the strict rational window).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow.floor_window`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow.floor_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

Let N ≥ 2 be a natural number and set t = 2N + 1. For every real r strictly between L(t) and U(t), there exists a real x > 1 such that r = mobSq(t, x) and ⌊x⌋ = ⌊(12N + 6)/19⌋. The tail bounds place halfTail(N) in this same interval.

The squared map decreases strictly for x ≥ 0. Comparing the rational endpoints and inverting the map gives 6t/19 < x < 6t/19 + 2/t. The remainder of 12N + 6 modulo 19 keeps this interval below the next integer for N ≥ 2 with N ≠ 4. At N = 4, the direct comparison mobSq(9, 3) < L(9) gives x < 3.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow.floor_window`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow.mobSq`
- Dependency: [D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/TailBounds](TailBounds.md)
