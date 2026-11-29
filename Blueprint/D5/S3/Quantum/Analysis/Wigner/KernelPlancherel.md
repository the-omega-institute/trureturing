# KernelPlancherel

## Abstract

Partial Plancherel for Wigner transforms in the mass-one quadratures.

**Theorem 1.1 (Wigner section transform).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_section_transform`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_section_transform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The Wigner integral equals a rescaled inverse Fourier transform of its relative-coordinate section in the pinned Fourier convention.

**Theorem 1.2 (Wigner norm sq).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For square-integrable kernels whose relative-coordinate sections satisfy the stated Schwartz and integrability hypotheses, the squared kernel integral equals 2 pi times the squared Wigner integral.

**Theorem 1.3 (Wigner trace star mul).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_trace_star_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_trace_star_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Under the stated square-integrable kernel, basis and relative-section hypotheses, the trace of the adjoint times the operator equals 2 pi times the squared Wigner integral.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_norm_sq`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_section_transform`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.wigner_trace_star_mul`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram](IntegralKernelGram.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PacketMass](PacketMass.md)
