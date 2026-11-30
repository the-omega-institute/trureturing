# Rational bounds for Feldman’s zeta tail

## Abstract

Strict rational bounds on the half-tail of the reciprocal-cube series.

Feldman’s continued-fraction question concerns the square root of this half-tail. The target is recorded in issue #36631. https://github.com/the-omega-institute/trureturing/issues/36631

**Definition 1.1 (Half of the convergent reciprocal-cube tail).**

Lean statement: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.halfTail`

*Formalization.* `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.halfTail` (`✓ std3`).

*Citation.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For each natural number N, halfTail(N) is one half of the convergent real sum of 1/(N + j + 1)³ over all natural j starting at zero. The first included term is (N + 1)⁻³. This is Feldman’s (ζ(3) − S_N)/2, where S_N sums the first N reciprocal cubes.

**Definition 1.2 (Lower rational bound).**

Lean statement: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.lower`

*Formalization.* `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.lower` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

The lower function is L(t) = 1/t² − 1/t⁴ + 7/(3t⁶) − 31/(3t⁸). The enclosure evaluates it at t = 2N + 1.

**Definition 1.3 (Upper rational bound).**

Lean statement: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.upper`

*Formalization.* `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.upper` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

The upper function is U(t) = L(t) + 381/(5t¹⁰).

**Theorem 1.4 (Strict bounds at every positive index).**

Lean statement: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.halfTail_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.halfTail_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For every natural N ≥ 1, with t = 2N + 1, the actual tail satisfies L(t) < halfTail(N) < U(t).

The half-tail decreases by 1/(2(N + 1)³) = 4/(t + 1)³ from N to N + 1. This decrement is strictly larger than L(t) − L(t + 2) and strictly smaller than U(t) − U(t + 2). All three sequences tend to zero, so the two comparisons give the strict enclosure by telescoping.

## References

- Truth anchor: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.halfTail`
- Truth anchor: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.halfTail_bounds`
- Truth anchor: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.lower`
- Truth anchor: `D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds.upper`
