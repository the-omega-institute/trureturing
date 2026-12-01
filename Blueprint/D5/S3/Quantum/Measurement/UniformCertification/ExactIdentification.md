# Exact six-qubit identification

## Abstract

The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target.

**Definition 1.1 (Target).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.target`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.target` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The target amplitude at each bitstring is the corresponding rational numerator entry, embedded in the complex numbers and divided by sqrt(596).

**Definition 1.2 (Competitor).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.competitor`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.competitor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The mixed density is the complex embedding of the normalized rational mixed matrix V Q V transpose divided by 596.

**Definition 1.3 (Fidelity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.fidelity`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.fidelity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite index type, complex amplitude v and density matrix rho, the real part of the trace of the product vv* rho is the squared fidelity.

**Theorem 1.4 (Hadamard unitary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.hadamard_unitary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.hadamard_unitary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The two-by-two Hadamard matrix with entries plus or minus 1/sqrt(2) is unitary.

**Theorem 1.5 (Two basis unique).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.two_basis_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.two_basis_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every complex six-qubit amplitude v, equality of all labelled computational outcomes and equality of all labelled Hadamard outcomes with the target imply equality of the Hermitian outer products.

**Theorem 1.6 (Six qubit exact).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.six_qubit_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.six_qubit_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The target has unit squared norm, and the mixed competitor is positive semidefinite with trace one. Any complex amplitude whose two labelled laws equal the target has the same outer product. All two-by-two complex unitaries give equal laws on the target and competitor. The squared fidelity is exactly 19798/22201.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.competitor`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.fidelity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.hadamard_unitary`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.six_qubit_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.target`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification.two_basis_unique`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/ComplexDistances](ComplexDistances.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/SingletAction](SingletAction.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/SingletSupport](SingletSupport.md)
