# Compact pure-state separation

## Abstract

The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification.

**Theorem 1.1 (Mass eq normsq).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.mass_eq_normSq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.mass_eq_normSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite complex amplitude v, the complex embedding of its sum of squared moduli equals the scalar product of v with itself.

**Theorem 1.2 (Target mass).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.target_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.target_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The sum of squared moduli of the target amplitude is one.

**Definition 1.3 (Summary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.summary`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.summary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For each six-qubit complex amplitude the summary is indexed by a setting (computational or Hadamard) and a labelled six-bit word, and contains its Born probability.

**Theorem 1.4 (Compact gap).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.compact_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.compact_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every positive beta, there exists a positive delta such that every normalized complex six-qubit amplitude with fidelity at most 1-beta has maximum-norm summary distance at least delta from the target.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.compact_gap`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.mass_eq_normSq`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.summary`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.target_mass`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification](ExactIdentification.md)
