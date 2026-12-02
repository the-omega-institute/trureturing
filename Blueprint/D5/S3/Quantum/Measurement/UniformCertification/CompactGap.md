# Compact pure-state separation

## Abstract

The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification.

**Definition 1.1 (Summary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.summary`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.summary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every register size, complex amplitude and single-qubit matrix U, the summary records the Born coordinates for the identity and U, indexed by setting and labelled bitstring.

**Theorem 1.2 (Compact gap).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.compact_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.compact_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For any register size and single-qubit matrix U, assume a normalized target amplitude. Suppose every normalized amplitude agreeing with the target on the labelled coordinates for the identity and U has the same outer product. For every beta > 0 there is a delta > 0 such that every normalized complex amplitude of squared fidelity at most 1 − beta to the target has maximum-norm summary distance at least delta.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.compact_gap`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/CompactGap.summary`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/PureContinuity](PureContinuity.md)
