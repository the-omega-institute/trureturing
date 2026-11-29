# MixedQCSRatio

## Abstract

Exact commutator and purity normalization for the mixed Wigner profiles.

**Theorem 1.1 (Schwartz commutator traces).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.schwartz_commutator_traces`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.schwartz_commutator_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For a jointly Schwartz kernel with real Schwartz Wigner transform, both weak-commutator squared traces equal 2 pi times the corresponding partial-derivative squared integrals, with dq dp.

**Theorem 1.2 (Exact wigner mass weak commutator bound).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.exact_wigner_mass_weak_commutator_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.exact_wigner_mass_weak_commutator_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For every real N at least one and every real E greater than zero, there exist jointly Schwartz position kernel and real Schwartz Wigner function with exact absolute mass N. The integral operator is positive and trace class with trace one and finite photon expectation. The two Hilbert–Schmidt commutator operators realize the full first position pairing and the Schwartz momentum pairing. The purity is positive and their squared trace sum is strictly less than 2 E times purity.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.exact_wigner_mass_weak_commutator_bound`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.schwartz_commutator_traces`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MixedSchwartzKernel](MixedSchwartzKernel.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MixedStatePurity](MixedStatePurity.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MomentumCommutator](MomentumCommutator.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy](OscillatorEnergy.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PositionCommutator](PositionCommutator.md)
