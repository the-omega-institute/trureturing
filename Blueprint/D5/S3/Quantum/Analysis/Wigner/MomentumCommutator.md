# MomentumCommutator

## Abstract

The weak one-mode momentum commutator for Schwartz position kernels.

**Definition 1.1 (Momentum Test).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.momentumTest`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.momentumTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Schrödinger momentum on Schwartz functions is minus i times the first derivative.

**Theorem 1.2 (Momentum commutator kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.momentum_commutator_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.momentum_commutator_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For a jointly Schwartz kernel the weak momentum commutator on Schwartz tests is represented by the kernel minus i times the derivative in direction (1,1).

**Definition 1.3 (Oscillator Test).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillatorTest`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillatorTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The oscillator differential expression on Schwartz functions is one half of minus the second derivative plus x² times the function.

**Definition 1.4 (Oscillator Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillatorKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillatorKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The oscillator differential expression acts in the output variable of the jointly Schwartz kernel.

**Theorem 1.5 (Oscillator kernel pair).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillator_kernel_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillator_kernel_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Integration by parts transfers the oscillator action on the output kernel variable to the Schwartz test in the operator pairing.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.momentumTest`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.momentum_commutator_kernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillatorKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillatorTest`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.oscillator_kernel_pair`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MomentumTransform](MomentumTransform.md)
