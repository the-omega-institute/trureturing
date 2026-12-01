# Common-unitary singlet action

## Abstract

The two-qubit determinant identity for the singlet factors over the three disjoint pairs via a bijection between their ordered sites and the six labels.

**Definition 1.1 (Singletcolumns).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.singletColumns`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.singletColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The rational column at each matching is the product over its three pairs of the difference of their two bits.

**Theorem 1.2 (Parallel columns).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.parallel_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.parallel_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every two-by-two complex matrix U, multiplication of V on the left by the sixfold common tensor power equals det(U) cubed times V.

**Theorem 1.3 (Parallel conjugate).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.parallel_conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.parallel_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every unitary U and arbitrary five-by-five complex A, conjugation of V A V* by the common tensor equals V A V*, because the determinant factor has modulus one.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.parallel_columns`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.parallel_conjugate`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SingletAction.singletColumns`
- Dependency: [D5/S3/Quantum/Algebra/Unitary/TensorSquareSinglet](../../Algebra/Unitary/TensorSquareSinglet.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/UniformBorn](UniformBorn.md)
