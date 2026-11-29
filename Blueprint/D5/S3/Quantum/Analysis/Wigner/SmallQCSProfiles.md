# SmallQCSProfiles

## Abstract

Exact phase-space mass and vanishing gradient ratio for Gaussian and packet mixtures.

**Theorem 1.1 (Thermal Profile schwartz).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalProfile_schwartz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalProfile_schwartz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive s the centered Gaussian profile is Schwartz.

**Definition 1.2 (Thermal Packet Profile).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketProfile`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketProfile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The real profile of one centered thermal Gaussian of weight 1-t and k translated packet profiles of weight t/k each.

**Definition 1.3 (Position Translated Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.positionTranslatedKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.positionTranslatedKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

A position translation by b replaces (x,y) by (x-b,y-b).

**Definition 1.4 (Thermal Packet Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The affine sum of the centered thermal kernel and k displaced pure kernels with weights 1-t and t/k.

**Theorem 1.5 (Wigner thermal Packet Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.wigner_thermalPacketKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.wigner_thermalPacketKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The real profile of the explicit affine translated mixture equals the Wigner integral of that mixed position kernel pointwise.

**Theorem 1.6 (Thermal packet exact profile).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_exact_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_exact_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For all real N at least one and all positive real E there is a finite translated thermal-packet kernel with a unit packet vector, exact Wigner absolute mass N, strictly positive Wigner squared integral, and sum of derivative squared integrals less than 2 E times that integral.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.positionTranslatedKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketProfile`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalProfile_schwartz`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_exact_profile`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.wigner_thermalPacketKernel`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PacketPureState](PacketPureState.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/ThermalGaussian](ThermalGaussian.md)
