# Six-qubit rational certificate

## Abstract

Five products of three singlets and an exact positive coefficient matrix supply the rational witness.

**Definition 1.1 (Singletcolumns).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.singletColumns`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.singletColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The rational column at each matching is the product over its three pairs of the difference of their two bits.

**Definition 1.2 (Targetcoefficients).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.targetCoefficients`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.targetCoefficients` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The rational coefficient vector is (3,-4,-3,-8,-5).

**Definition 1.3 (Mixedcoefficients).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixedCoefficients`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixedCoefficients` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The symmetric five-by-five matrix Q has rows (15,-9,-6,-19,-12), (-9,16,8,27,16), (-6,8,9,19,14), (-19,27,19,54,35), and (-12,16,14,35,25).

**Theorem 1.4 (Target norm).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.target_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.target_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The trace of the unnormalized rational target outer product is 596.

**Theorem 1.5 (Matching diagonal).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.matching_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.matching_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every labelled six-bit word, the two rational numerator matrices have the same diagonal entry.

**Theorem 1.6 (Mixed trace).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixed_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixed_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The mixed numerator has trace 596, by equality of the diagonal entries.

**Theorem 1.7 (Mixed positive).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixed_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixed_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The complex embedding of the normalized rational mixed matrix is positive semidefinite. An exact LDL transpose factorization has positive pivots 15, 53/5, 253/53, 1438/759 and 1407/1438.

**Theorem 1.8 (Gram fidelity numerator).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.gram_fidelity_numerator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.gram_fidelity_numerator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The trace of the product of the two unnormalized rational numerators is 316768.

**Theorem 1.9 (Exact fidelity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.exact_fidelity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.exact_fidelity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The rational trace product of the two normalized matrices is 19798/22201.

**Theorem 1.10 (Exact infidelity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.exact_infidelity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.exact_infidelity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

One minus the rational trace product is 2403/22201.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.exact_fidelity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.exact_infidelity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.gram_fidelity_numerator`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.matching_diagonal`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixedCoefficients`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixed_positive`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.mixed_trace`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.singletColumns`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.targetCoefficients`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SixQubitData.target_norm`
