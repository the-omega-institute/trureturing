# ThermalGaussian

## Abstract

The centered thermal Gaussian kernel and its real-quadrature transform.

**Definition 1.1 (Thermal Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The centered thermal kernel at (x,y) is exp(-((x+y)/2)²/s-s(x-y)²/4)/sqrt(pi s).

**Definition 1.2 (Thermal Profile).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The real centered Gaussian at (q,p) is exp(-(q²+p²)/s)/(pi s).

**Theorem 1.3 (Thermal Kernel wigner).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalKernel_wigner`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalKernel_wigner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the Wigner transform of the thermal kernel is its centered Gaussian profile.

**Theorem 1.4 (Thermal Profile integrals).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile_integrals`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the profile has signed and absolute mass one and squared integral 1/(2 pi s).

**Definition 1.5 (Quadrature Directions).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.quadratureDirections`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.quadratureDirections` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The two unit coordinate vectors (1,0) and (0,1) in the real phase plane.

**Theorem 1.6 (Thermal Profile gradient integral).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile_gradient_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile_gradient_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the sum of squared directional-derivative integrals is 1/(pi s²).

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.quadratureDirections`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalKernel_wigner`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile_gradient_integral`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.thermalProfile_integrals`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/GaussianPackets](GaussianPackets.md)
