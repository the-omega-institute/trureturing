# PositionCommutator

## Abstract

Weak position commutators and the momentum derivative of the Wigner transform.

**Definition 1.1 (Position Mul).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.positionMul`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.positionMul` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Multiplication by x of a complex L² vector on the full first domain, where x times the vector belongs to L².

**Theorem 1.2 (Position commutator kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.position_commutator_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.position_commutator_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

When the kernel and its relative-coordinate product are in L², the operator with kernel (x-y)K(x,y) realizes the weak commutator on the full first position domain.

**Theorem 1.3 (Wigner position derivative).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.wigner_position_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.wigner_position_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The Wigner transform of the position commutator kernel (x-y)K(x,y) equals i times the momentum derivative of the Wigner transform of K, with the stated Schwartz section hypothesis.

**Theorem 1.4 (Position commutator trace sq).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.position_commutator_trace_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.position_commutator_trace_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Under the stated kernel and section assumptions, the Hilbert–Schmidt square of the position commutator is 2 pi times the corresponding Wigner derivative square integral.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.positionMul`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.position_commutator_kernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.position_commutator_trace_sq`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionCommutator.wigner_position_derivative`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/KernelPlancherel](KernelPlancherel.md)
