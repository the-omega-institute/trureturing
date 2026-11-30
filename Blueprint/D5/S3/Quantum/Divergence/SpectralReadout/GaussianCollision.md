# Exact collisions for Gaussian spectral readouts

## Abstract

Finitely many prescribed Gaussian readouts admit exact collisions in unrestricted dimension.

**Theorem 1.1 (Arbitrarily different divergences with identical readouts).**

Lean statement: `D5/S3/Quantum/Divergence/SpectralReadout/GaussianCollision.exists_gaussian_readout_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/SpectralReadout/GaussianCollision.exists_gaussian_readout_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mingyu Liu and Xian Shi (2026). *Estimating the Quantum Hockey-Stick Divergence on Near-Term Quantum Hardware*. DOI: [10.48550/arXiv.2611.37539](https://doi.org/10.48550/arXiv.2611.37539). URL: <https://arxiv.org/abs/2611.37539v1>.

*Commentary.*

Fix a threshold γ ≥ 1 and a finite set of positive inverse widths. For every ε > 0 there are two pairs of diagonal density matrices in a common finite dimension. Their Gaussian spectral readouts agree at every prescribed width. The first pair's hockey-stick divergence lies strictly between zero and ε, and the second pair's divergence is one.

The proof chooses small positive spectral coordinates whose readout derivatives form a basis. A local implicit function adjusts those coordinates as the remaining mass is distributed over many identical eigenvalues. Opposite signs pair the positive and negative masses, and one common coordinate fixes the contrast trace.

The result concerns the exact scalar population readings of equation (5). For observers restricted to those readings, the supremum of the worst-case absolute estimation error over finite dimensions is at least one half. A uniform dimension bound permits the spectrum identification proved in the companion module.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/SpectralReadout/GaussianCollision.exists_gaussian_readout_collision`
- Dependency: [D5/S3/Quantum/Divergence/ConditionalHockeyStickOrthogonalReduction](../ConditionalHockeyStickOrthogonalReduction.md)
- Dependency: [D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification](GaussianReadoutIdentification.md)
- Dependency: [D5/S3/Quantum/Dynamics/EntropyProductionCoherenceDeletionIdentity](../../Dynamics/EntropyProductionCoherenceDeletionIdentity.md)
