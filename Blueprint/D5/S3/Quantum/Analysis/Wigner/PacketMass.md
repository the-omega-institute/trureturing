# PacketMass

## Abstract

Interference between ternary-separated Gaussian packets gives unbounded Wigner mass.

**Definition 1.1 (Packet Sum).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSum`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The finite sum of real Gaussian packets multiplied by a real normalization factor and embedded into complex wavefunctions.

**Definition 1.2 (Packet Sum Vector).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSumVector`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSumVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The finite scaled packet sum interpreted as an L² vector.

**Theorem 1.3 (Packet Sum Vector ae).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSumVector_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSumVector_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The L² vector agrees almost everywhere with the pointwise packet sum.

**Theorem 1.4 (Packet wigner integral).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The signed real Wigner integral equals the squared L² norm of the packet vector.

**Theorem 1.5 (Packet wigner square integral).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_square_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_square_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The squared real Wigner integral equals the fourth power of the vector norm divided by 2 pi.

**Theorem 1.6 (Packet wigner schwartz).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_schwartz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_schwartz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The real Wigner transform of the finite packet sum is Schwartz.

**Theorem 1.7 (Packet wigner mass unbounded).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_mass_unbounded`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_mass_unbounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For every real target, a finite normalized packet sum has absolute Wigner mass strictly above the target. Distinct ternary pair midpoints separate the interference terms.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSum`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSumVector`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packetSumVector_ae`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_integral`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_mass_unbounded`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_schwartz`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketMass.packet_wigner_square_integral`
- Dependency: [D5/S3/Analytic/Measure/SeparatedTranslateNorms](../../../Analytic/Measure/SeparatedTranslateNorms.md)
- Dependency: [D5/S3/Quantum/Analysis/GaussianSchwartz](../GaussianSchwartz.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/GaussianPackets](GaussianPackets.md)
