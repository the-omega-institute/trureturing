# Strict concurrence tails in the physical Bell tetrahedron

## Abstract

Concurrence tail probabilities and conditional CHSH moments for Bell-diagonal states.

**Theorem 1.1 (Volume above a concurrence threshold).**

$$P(C>a)=\frac{V(A_a)}{V(T)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail.concurrenceTail_volume_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

Use three-dimensional correlation volume divided by the volume of the physical Bell tetrahedron. For a nonnegative threshold a below one, the strict concurrence tail consists of four disjoint caps. In each cap the winning Bell weight is strictly greater than (1+a)/2. The four nonnegative weights sum to one.

Reflect each cap by the signs of its Bell vertex. At concurrence c its projection in the first two coordinates has area (1−c)²/2. The sum of the three coordinates is 1+2c, so the volume of one cap is the integral of (1−c)² from a to one. Thus the normalized volume is 1 for a<0, (1−a)³/2 for 0≤a<1, and 0 for a≥1. Here A is the strict concurrence tail and T is the tetrahedron.

**Theorem 1.2 (Squared CHSH half-score above a concurrence threshold).**

$$a<1\implies \frac{\int_{A_a}Q\,dV}{V(A_a)}=M(a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail.concurrenceTail_score_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

The numerator is the integral of the squared optimized CHSH half-score over the strict concurrence tail. The denominator is the volume of that event and is positive for all thresholds below one.

For a nonnegative threshold below one, weight the projected slice mean (19c²+22c+13)/27 by (1−c)² and integrate from a to one. The four equal cap contributions cancel in the ratio. The resulting mean M(a) is (19a²+37a+34)/45. A negative threshold gives the ambient tetrahedron mean 47/90.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail.concurrenceTail_score_second_moment`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail.concurrenceTail_volume_normalized`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment](VolumeMoment.md)
