# ThermalState

## Abstract

Centered thermal Wigner profiles and positive trace-one kernel realization.

**Definition 1.1 (Thermal Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The centered thermal kernel at (x,y) is exp(-((x+y)/2)²/s-s(x-y)²/4)/sqrt(pi s).

**Definition 1.2 (Thermal Profile).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The real centered Gaussian at (q,p) is exp(-(q²+p²)/s)/(pi s).

**Theorem 1.3 (Thermal Kernel wigner).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalKernel_wigner`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalKernel_wigner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the Wigner transform of the thermal kernel is its centered Gaussian profile.

**Theorem 1.4 (Thermal Profile integrals).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile_integrals`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the profile has signed and absolute mass one and squared integral 1/(2 pi s).

**Definition 1.5 (Quadrature Directions).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.quadratureDirections`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalState.quadratureDirections` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The two unit coordinate vectors (1,0) and (0,1) in the real phase plane.

**Theorem 1.6 (Thermal Profile gradient integral).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile_gradient_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile_gradient_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the sum of squared directional-derivative integrals is 1/(pi s²).

**Definition 1.7 (Thermal Feature).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The auxiliary Gaussian feature column at x is the normalized envelope at x multiplied by a packet at center sqrt(s-1/s) x.

**Theorem 1.8 (Mem Lp thermal Feature).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalFeature`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalFeature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the feature kernel is square integrable.

**Theorem 1.9 (Thermal Feature gram).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For s at least one the integral of the two feature columns is exactly the centered thermal kernel.

**Theorem 1.10 (Mem Lp thermal Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For s at least one the centered thermal kernel belongs to L² on the product of the two position measures.

**Theorem 1.11 (Position basis).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.position_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.position_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Complex Lebesgue L² on the real line admits a Hilbert basis over a countable index set.

**Theorem 1.12 (Thermal state).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermal_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermal_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For s at least one the actual centered thermal integral operator is positive and trace class with trace one.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalFeature`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.position_basis`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.quadratureDirections`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature_gram`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalKernel_wigner`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile_gradient_integral`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalProfile_integrals`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermal_state`
- Dependency: [D5/S3/Observer/HilbertGeometry/HilbertPathFundamentalTheorem](../../../Observer/HilbertGeometry/HilbertPathFundamentalTheorem.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/GaussianPackets](GaussianPackets.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram](IntegralKernelGram.md)
