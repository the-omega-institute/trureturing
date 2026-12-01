# Fidelity bounds for probabilities

## Abstract

A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability.

**Theorem 1.1 (Unitary mass).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.unitary_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.unitary_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite index type, every unitary U and complex amplitude v, the sum of squared moduli is preserved by U.

**Theorem 1.2 (Pure fidelity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.pure_fidelity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.pure_fidelity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every pair of finite complex amplitudes, fidelity to the outer product of the second is the squared modulus of their scalar product.

**Theorem 1.3 (Mass smul).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.mass_smul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.mass_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite amplitude v and complex scalar c, the squared mass of c v equals the squared modulus of c times the mass of v.

**Theorem 1.4 (Mass sub).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.mass_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.mass_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The mass of the difference of two arbitrary amplitudes equals their masses added minus twice the real part of their scalar product.

**Theorem 1.5 (Phase alignment).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.phase_alignment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.phase_alignment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every two normalized finite complex amplitudes v,w there is a complex scalar c of squared modulus one for which the mass of v-cw is at most twice one minus the squared fidelity.

**Theorem 1.6 (Event phase).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.event_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.event_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every common matrix, amplitude, finite set of bitstrings, and unit-modulus scalar c, the event probability is invariant under scaling the amplitude by c.

**Theorem 1.7 (Event fidelity bound).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.event_fidelity_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.event_fidelity_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every size n, common unitary U, pair of normalized complex amplitudes v,w and finite labelled outcome event E, the absolute event-probability difference is at most 2 sqrt(2(1-F)), where F is their squared fidelity.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.event_fidelity_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.event_phase`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.mass_smul`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.mass_sub`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.phase_alignment`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.pure_fidelity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/PureContinuity.unitary_mass`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/UniformBorn](UniformBorn.md)
