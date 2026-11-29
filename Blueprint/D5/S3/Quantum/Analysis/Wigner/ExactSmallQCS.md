# ExactSmallQCS

## Abstract

The exact prescribed-mass infimum for the one-mode weak commutator ratio.

**Definition 1.1 (Squared Quadrature Values).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

At real mass N this set contains the ratio of the sum of adjoint-product commutator traces to twice the purity for positive trace-one integral operators with square-integrable kernels, integrable real Wigner profile of exact absolute mass N, and Hilbert–Schmidt weak commutators on both full first domains.

**Theorem 1.2 (Squared Quadrature Values pos).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Every member of the squared quadrature ratio set is strictly positive.

**Theorem 1.3 (Squared Quadrature Values approach zero).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_approach_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_approach_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For every real N at least one and every positive real squared threshold E there exists a member of the squared quadrature ratio set strictly below E. The construction uses the finite-photon theorem and extends its momentum pairing to the full first domain.

**Theorem 1.4 (Squared Quadrature Values infimum).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_infimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_infimum` (`✓ std3`). ∎

*Resolves.* `Problems/arnhem-2026-wigner-negativity-qcs` (refuted) by `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_infimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"arnhem-2026-wigner-negativity-qcs","declaration_gid":"D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_infimum","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For every real N at least one the infimum of the squared quadrature ratio set is zero and zero is absent from the set. Taking E equal to epsilon squared gives QCS strictly below every epsilon greater than zero, so the minimum in Arnhem et al. Eq. (130) is unattained at every finite level. The infimum interpretation gives zero identically and refutes the unrestricted divergence (131) and asymptotic (132).

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_approach_zero`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_infimum`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.squaredQuadratureValues_pos`
- Dependency: [D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio](MixedQCSRatio.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/QuadratureDomains](QuadratureDomains.md)
