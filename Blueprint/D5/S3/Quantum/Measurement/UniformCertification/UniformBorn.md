# Uniform measurement laws

## Abstract

Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint.

**Definition 1.1 (Parallel).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n and single-qubit matrix U, the entry at labelled words b and c is the product of U(b_j,c_j) over all n sites.

**Definition 1.2 (Born).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.born`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.born` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every register size, operator U, complex matrix rho and label b, take the real part of the b diagonal entry of the conjugated matrix under the common tensor power.

**Theorem 1.3 (Mass eq normsq).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.mass_eq_normSq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.mass_eq_normSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite complex amplitude v, the complex embedding of its sum of squared moduli equals the scalar product of v with itself.

**Definition 1.4 (Fidelity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.fidelity`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.fidelity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite index type, complex amplitude v and density matrix rho, the real part of the trace of the product vv* rho is the squared fidelity.

**Theorem 1.5 (Parallel one).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n, the parallel tensor of the identity matrix is the identity on the labelled bitstrings.

**Theorem 1.6 (Parallel unitary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel_unitary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel_unitary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n and unitary U, the tensor power parallel(n,U) is unitary.

**Theorem 1.7 (Born pure).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.born_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.born_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n, single-qubit matrix U, complex amplitude v and label b, the pure-matrix Born coordinate equals the squared modulus of the b-coordinate of parallel(n,U) applied to v.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.born`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.born_pure`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.fidelity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.mass_eq_normSq`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel_one`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/UniformBorn.parallel_unitary`
