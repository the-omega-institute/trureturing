# An isolated complex Hadamard matrix with positive defect

## Abstract

Prove isolation with positive defect for a complex Hadamard matrix.

**Definition 1.1 (An isolated dephased matrix with a nonzero tangent).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.claim`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.claim` (`✓ std3`).

*Citation.* Shannon Hall and Remus Nicoară (2026). *An isolated complex Hadamard matrix with nonzero defect*. DOI: [10.48550/arXiv.2611.20136](https://doi.org/10.48550/arXiv.2611.20136). URL: <https://arxiv.org/abs/2611.20136v2>.

*Commentary.*

There exists a square complex matrix of positive order with unit-modulus entries, orthogonal rows and first row and column equal to one. It has a nonzero real tangent with zero first row and column that solves the linearized row equations. In some entrywise neighborhood, the matrix is the only dephased complex Hadamard matrix.

**Theorem 1.2 (Existence of an isolated matrix with positive defect).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shannon Hall and Remus Nicoară (2026). *An isolated complex Hadamard matrix with nonzero defect*. DOI: [10.48550/arXiv.2611.20136](https://doi.org/10.48550/arXiv.2611.20136). URL: <https://arxiv.org/abs/2611.20136v2>.

*Commentary.*

The witness has order thirteen. The matrix and tangent use the exponent and integer tables of Hall and Nicoara. A finite-field certificate reduces a square minor of the linearized row equations and checks that its pivots are nonzero.

A linear combination cancels the first-order row equations. Compactness of normalized chords would give a tangent of norm one with vanishing second-order obstruction. The kernel is a line, and the quadratic coefficient on its generator is nonzero.

## References

- Truth anchor: `D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.claim`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.result`
