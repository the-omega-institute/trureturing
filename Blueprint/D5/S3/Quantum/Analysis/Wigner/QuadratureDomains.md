# QuadratureDomains

## Abstract

Extension of weak momentum commutator pairings to the first Fourier domain.

**Definition 1.1 (Momentum Mul).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.momentumMul`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.momentumMul` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The full first Schrödinger momentum domain consists of L² vectors whose Fourier transform times the real frequency belongs to L². The action is inverse Fourier transform of that product multiplied by 2 pi.

**Theorem 1.2 (Momentum commutator extend from schwartz).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.momentum_commutator_extend_from_schwartz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.momentum_commutator_extend_from_schwartz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

A bounded weak momentum commutator pairing on Schwartz tests extends to all pairs in the full first Fourier-multiplier domain by Fourier transport of position graph density.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.momentumMul`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.momentum_commutator_extend_from_schwartz`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MomentumCommutator](MomentumCommutator.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PositionNonattainment](PositionNonattainment.md)
