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

For real t, the centered thermal profile has coefficient 1 − t/2. Each of the k packet profiles translated in position by i times the spacing, for i from 1 to k, has coefficient t/(2k).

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

For real t, the centered thermal kernel has coefficient 1 − t/2. Each of the k pure kernels translated in position by i times the spacing, for i from 1 to k, has coefficient t/(2k).

**Theorem 1.5 (Joint Schwartz regularity of the thermal-packet kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_kernel_schwartz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_kernel_schwartz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Let k and m be arbitrary natural numbers and let the packet wavefunction be a finite sum of m Gaussian packets with real centers, scaled by a real number r. For every thermal width s > 0 and all real spacing d and affine parameter t, the resulting thermal-packet kernel agrees pointwise with a complex-valued Schwartz function of the two position variables.

**Theorem 1.6 (Wigner thermal Packet Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.wigner_thermalPacketKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.wigner_thermalPacketKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For s > 0 and a finite packet superposition, the Wigner transform of the mixed position kernel equals its real thermal-packet profile at every phase-space point, for any real spacing and t.

**Theorem 1.7 (Thermal packet exact profile).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_exact_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_exact_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For all real N at least one and all positive real E there is a finite translated thermal-packet kernel with s > 1, positive packet count and spacing, t in [0,1], a unit packet vector, exact Wigner absolute mass N, strictly positive Wigner squared integral, and sum of derivative squared integrals less than 2 E times that integral.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.positionTranslatedKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalPacketProfile`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermalProfile_schwartz`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_exact_profile`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.thermal_packet_kernel_schwartz`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.wigner_thermalPacketKernel`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PacketPureState](PacketPureState.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/ThermalState](ThermalState.md)
