# Exact tail of the synchronization weight

## Abstract

The positive-lag tail of the synchronization weight is a scaled first-order modified Bessel integral.

**Definition 1.1 (Weight defined by the speed integral).**

Lean statement: `D5/S3/Analytic/Bessel/SynchronizationWeightTail.synchronizationWeight`

*Formalization.* `D5/S3/Analytic/Bessel/SynchronizationWeightTail.synchronizationWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* NIST Digital Library of Mathematical Functions (2026). *Modified Bessel functions, integral representations*. DOI: [10.18434/T4J30S](https://doi.org/10.18434/T4J30S). URL: <https://dlmf.nist.gov/10.32.E9>.

*Commentary.*

For positive speed cap B and positive lag t, the weight is 2/π times the integral of √(B²+u²) exp(−t√(B²+u²)) over u > 0.

**Theorem 1.2 (Tail integral beyond a positive lag threshold).**

Lean statement: `D5/S3/Analytic/Bessel/SynchronizationWeightTail.synchronizationWeight_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Bessel/SynchronizationWeightTail.synchronizationWeight_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* NIST Digital Library of Mathematical Functions (2026). *Modified Bessel functions, integral representations*. DOI: [10.18434/T4J30S](https://doi.org/10.18434/T4J30S). URL: <https://dlmf.nist.gov/10.32.E9>.

*Commentary.*

For B > 0 and R > 0 the weight is integrable on t > R, and its integral there is (2B/π) K₁(BR). Here K₁ is the first-order modified Bessel function given by its hyperbolic integral.

First integrate the nonnegative speed-lag kernel in t. The speed factor cancels and the resulting exponential is dominated by exp(−Ru) for u > 0. This proves joint integrability and permits the change of order. Substituting u = B sinh(v) gives √(B²+u²) = B cosh(v) and the Jacobian B cosh(v). The transformed kernel is integrable by the Gaunt module's Bessel-kernel lemma at order one. Factoring out B gives the first-order Bessel integral.

## References

- Truth anchor: `D5/S3/Analytic/Bessel/SynchronizationWeightTail.synchronizationWeight`
- Truth anchor: `D5/S3/Analytic/Bessel/SynchronizationWeightTail.synchronizationWeight_tail`
- Dependency: [D5/S3/Analytic/GammaGammaNBU/Result](../GammaGammaNBU/Result.md)
- Dependency: [D5/S3/Analytic/GauntBesselTail/Result](../GauntBesselTail/Result.md)
