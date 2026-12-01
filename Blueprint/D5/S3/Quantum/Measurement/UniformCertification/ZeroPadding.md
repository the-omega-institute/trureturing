# Uniform gaps after zero padding

## Abstract

A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits.

**Definition 1.1 (Pad).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every k and six-qubit amplitude v, pad is the product of v with the amplitude supported at the all-zero k-bit string, transported through the append equivalence.

**Definition 1.2 (Padstate).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padState`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padState` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

Append k zeros to a matrix by the Kronecker product with the pure zero-ancilla projector and reindex by the append equivalence.

**Theorem 1.3 (Pad pure).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every k and amplitude v, padding its outer product equals the outer product of its padded amplitude.

**Theorem 1.4 (Pad mass).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every k and amplitude v, padding preserves the total squared mass.

**Theorem 1.5 (Padded ambiguity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padded_ambiguity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padded_ambiguity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every k, the padded target is normalized, the padded mixed matrix is positive semidefinite with trace one, every uniform unitary gives identical labelled Born probabilities, and the squared fidelity remains 19798/22201.

**Definition 1.6 (Paddedsummary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.paddedSummary`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.paddedSummary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every k and padded amplitude, the summary contains the labelled first-six marginal probabilities in each of two bases and the all-zero ancillary probability in the computational basis.

**Theorem 1.7 (Summarysetting unitary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.summarySetting_unitary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.summarySetting_unitary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

Every summary coordinate selects a unitary setting: identity or Hadamard.

**Theorem 1.8 (Padded gap).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padded_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padded_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

There exists a positive real d, independent of the number of zero qubits, such that every normalized complex competitor with padded fidelity at most 9/10 has summary distance at least d in the maximum norm.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padState`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad_mass`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.pad_pure`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.paddedSummary`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padded_ambiguity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.padded_gap`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding.summarySetting_unitary`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/PureContinuity](PureContinuity.md)
