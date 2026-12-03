# Independent finite-copy estimates

## Abstract

A coordinate frequency is an average of indicator variables, with centered product terms of distinct copies integrating to zero. Its mean square error is at most the reciprocal sample count. Markov’s inequality and a finite union bound control simultaneous errors.

**Definition 1.1 (Sampleweight).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.sampleWeight`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Sampling.sampleWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every finite setting and outcome type, sample count m and transcript x, its independent product probability is the product of the setting-dependent probabilities over all setting-copy pairs.

**Definition 1.2 (Frequency).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.frequency`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Sampling.frequency` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every event family, sample count and transcript, the frequency at each coordinate is the sum of its sample indicators divided by m.

**Definition 1.3 (Eventmean).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.eventMean`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Sampling.eventMean` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every setting-dependent probability family and event family, the exact mean is the sum of each outcome probability times its event indicator.

**Theorem 1.4 (Weight sum).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.weight_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Sampling.weight_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every setting-dependent law whose weights sum to one in each setting and any sample count m, the independent product weights sum to one.

**Theorem 1.5 (Concentration).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.concentration`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Sampling.concentration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

Let I and A be finite index and outcome types, with decidable equality on I. For each i in I, let p(i,a) be nonnegative real weights on A summing to one, and let E(i,a) be a Boolean event. For a natural number m > 0 and a real tolerance e > 0, take m independent outcomes per index under the product law. The total weight of histories x of type I × Fin m → A with at least one i whose empirical E-frequency differs from its p-mean by at least e is at most card(I)/(m e²).

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.concentration`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.eventMean`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.frequency`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.sampleWeight`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Sampling.weight_sum`
