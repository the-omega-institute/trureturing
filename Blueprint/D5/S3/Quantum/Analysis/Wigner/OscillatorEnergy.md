# OscillatorEnergy

## Abstract

Finite photon expectation for one-mode Schwartz position kernels.

**Theorem 1.1 (One mode hermite tests).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.one_mode_hermite_tests`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.one_mode_hermite_tests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The physical Hermite functions with unit mass, frequency and Planck parameter are Schwartz, are normalized in L², obey the oscillator eigenvalue equation n+1/2 and form an orthonormal family.

**Theorem 1.2 (One mode oscillator basis).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.one_mode_oscillator_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.one_mode_oscillator_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The physical normalized Hermite eigenfunctions form a complete Hilbert basis in complex position L².

**Theorem 1.3 (Oscillator weighted diagonal summable).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.oscillator_weighted_diagonal_summable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.oscillator_weighted_diagonal_summable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Three actions of the oscillator on the output kernel yield a summable bound on the n-weighted diagonal of a jointly Schwartz integral kernel in the specified normalized eigenfunctions.

**Definition 1.4 (Finite Photon Expectation).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.FinitePhotonExpectation`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.FinitePhotonExpectation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

There exists a complete normalized physical Hermite Hilbert basis with the stated pointwise functions and oscillator eigenvalues n+1/2 in which the sum of n times the real diagonal of the operator is summable.

**Theorem 1.5 (Schwartz kernel finite photon expectation).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.schwartz_kernel_finite_photon_expectation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.schwartz_kernel_finite_photon_expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Every jointly Schwartz integral kernel has finite photon expectation in the physical oscillator basis.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.FinitePhotonExpectation`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.one_mode_hermite_tests`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.one_mode_oscillator_basis`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.oscillator_weighted_diagonal_summable`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.schwartz_kernel_finite_photon_expectation`
- Dependency: [D5/S3/Quantum/Analysis/Hermite/PhysicalProductOrthonormality](../Hermite/PhysicalProductOrthonormality.md)
- Dependency: [D5/S3/Quantum/Analysis/PhysicalHermiteTests](../PhysicalHermiteTests.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MomentumCommutator](MomentumCommutator.md)
