# MixedState

## Abstract

Positive trace-one realization of the exact thermal-packet Wigner mixtures.

**Theorem 1.1 (Thermal packet state).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MixedState.thermal_packet_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/MixedState.thermal_packet_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For thermal width s ≥ 1, a positive packet count k, a unit position L² vector represented almost everywhere by the packet wavefunction, any real spacing, and t in [0,1], the mixture with weights 1 − t/2 and t/(2k) defines a positive trace-class operator of trace one.

**Theorem 1.2 (Exact wigner mass state).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MixedState.exact_wigner_mass_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/MixedState.exact_wigner_mass_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For each real absolute mass N ≥ 1 and positive squared threshold E, a positive trace-one integral operator realizes the exact translated profile with positive squared integral and a summed derivative square integral less than 2 E times that integral.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MixedState.exact_wigner_mass_state`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MixedState.thermal_packet_state`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernelLinearity](../NullConeGravity/IntegralKernelLinearity.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/TraceAlgebra](../TraceClass/TraceAlgebra.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PacketPureState](PacketPureState.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles](SmallQCSProfiles.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/ThermalState](ThermalState.md)
