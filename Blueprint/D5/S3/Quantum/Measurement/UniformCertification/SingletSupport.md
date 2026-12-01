# Weight-three support reconstruction

## Abstract

The twenty weight-three coordinates can be reconstructed from five selected coordinates and fifteen Walsh coordinates outside weight three. The rational matrix identity forces the latter contributions to vanish.

**Theorem 1.1 (Singlet span).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SingletSupport.singlet_span`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SingletSupport.singlet_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every complex six-qubit amplitude v supported on weight three whose Walsh transform also has weight-three support, there exists a complex five-vector z with Vz=v.

**Theorem 1.2 (Target support).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/SingletSupport.target_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/SingletSupport.target_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every labelled word of weight different from three the unnormalized target amplitude vanishes.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SingletSupport.singlet_span`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/SingletSupport.target_support`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/SixQubitData](SixQubitData.md)
