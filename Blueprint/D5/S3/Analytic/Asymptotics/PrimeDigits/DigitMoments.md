# Leading-digit moment identities

## Abstract

The weight is the indicator of digit d. Scaling by the decade leaves the digit condition invariant. The complete decades contribute a geometric sum and a geometrically weighted logarithmic moment. The final partial interval gives the indicators in Hyman's equations (3) and (4).

**Theorem 1.1 (Leading-digit moment identities).**

$$\forall N \in \mathbb{R}, \forall d \in \mathbb{N}, 1 \leq N \land 1 \leq d \land d \leq 9 \longrightarrow (\int_{0}^{1} \operatorname{weight}\left(d, N \cdot u\right) du = P\left(d, \operatorname{eta}\left(N\right)\right)) \land (\int_{0}^{1} \operatorname{weight}\left(d, N \cdot u\right) \cdot (-\log\left(u\right)) du - P\left(d, \operatorname{eta}\left(N\right)\right) = \phi\left(d, \operatorname{eta}\left(N\right)\right) \cdot \log\left(10\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments.scaled_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* James M. Hyman (2026). *Leading Digits of Primes: Closed Forms to All Orders, Divergence and the Riemann Hypothesis*. DOI: [10.48550/arXiv.2612.00674](https://doi.org/10.48550/arXiv.2612.00674). URL: <https://arxiv.org/pdf/2612.00674v1>.

*Commentary.*

The weight is the indicator of digit d. Scaling by the decade leaves the digit condition invariant. The complete decades contribute a geometric sum and a geometrically weighted logarithmic moment. The final partial interval gives the indicators in Hyman's equations (3) and (4).

The zeroth moment is P. Subtracting it from the first moment with weight -log(u) gives Phi times log(10).

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments.scaled_moments`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry](DigitGeometry.md)
