# ThermalState

## Abstract

Positive trace-one realization of the centered thermal Wigner kernel.

**Definition 1.1 (Thermal Feature).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The auxiliary Gaussian feature column at x is the normalized envelope at x multiplied by a packet at center sqrt(s-1/s) x.

**Theorem 1.2 (Mem Lp thermal Feature).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalFeature`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalFeature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the feature kernel is square integrable.

**Theorem 1.3 (Thermal Feature gram).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For s at least one the integral of the two feature columns is exactly the centered thermal kernel.

**Theorem 1.4 (Mem Lp thermal Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.memLp_thermalKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For s at least one the centered thermal kernel belongs to L² on the product of the two position measures.

**Theorem 1.5 (Position basis).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ThermalState.position_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ThermalState.position_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Complex Lebesgue L² on the real line admits a Hilbert basis over a countable index set.

**Theorem 1.6 (Thermal state).**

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
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermalFeature_gram`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ThermalState.thermal_state`
- Dependency: [D5/S3/Quantum/Analysis/IntegralKernelGram](../IntegralKernelGram.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/ThermalGaussian](ThermalGaussian.md)
