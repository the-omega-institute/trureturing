# PacketPureState

## Abstract

Rank-one realization and trace of a pure position kernel.

**Theorem 1.1 (Rank One trace).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketPureState.rankOne_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketPureState.rankOne_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The trace of a rank-one operator from a vector to itself is its squared norm.

**Theorem 1.2 (Mem Lp pure Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketPureState.memLp_pureKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketPureState.memLp_pureKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

An L² wavefunction defines a square-integrable pure position kernel.

**Theorem 1.3 (Rank One position Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PacketPureState.rankOne_positionKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PacketPureState.rankOne_positionKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The integral operator with the pure position kernel of an L² vector agrees with its rank-one operator.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketPureState.memLp_pureKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketPureState.rankOne_positionKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PacketPureState.rankOne_trace`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondKernelHS](../NullConeGravity/NullDiamondKernelHS.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Basic](../TraceClass/Basic.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PacketMass](PacketMass.md)
