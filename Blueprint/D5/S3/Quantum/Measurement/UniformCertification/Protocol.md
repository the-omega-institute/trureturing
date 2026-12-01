# Adaptive finite-copy certification

## Abstract

A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies.

**Definition 1.1 (Density).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Density`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Density` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

A finite complex square matrix on the n-bit labels is a density exactly when it is positive semidefinite and its complex trace is one.

**Definition 1.2 (Pure).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Pure`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Pure` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

A matrix is pure exactly when it is the outer product of some complex amplitude of total squared mass one.

**Theorem 1.3 (Pure density).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.pure_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.pure_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n, every pure matrix is a density matrix.

**Theorem 1.4 (Born nonneg).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.born_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.born_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n, single-qubit matrix U, density rho and labelled outcome, the Born coordinate is nonnegative.

**Theorem 1.5 (Born sum).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.born_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.born_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every n, unitary U and density rho, the sum of all labelled Born coordinates is one.

**Definition 1.6 (Transcript).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.transcript`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.transcript` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

A deterministic policy at each of T rounds selects any two-by-two unitary from the prior labelled outcomes. Its transcript law is the product of the corresponding Born coordinates.

**Definition 1.7 (Acceptance).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.acceptance`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.acceptance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every policy and matrix the acceptance is the sum over all accepting labelled transcripts of their transcript probabilities.

**Definition 1.8 (Randomizedacceptance).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.randomizedAcceptance`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.randomizedAcceptance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every randomized policy and input matrix the acceptance is the integral of the deterministic acceptance over the policy probability measure.

**Theorem 1.9 (Adaptive transcript).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.adaptive_transcript`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.adaptive_transcript` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every size n, copy count T, deterministic adaptive policy and pair of matrices, if every unitary and labelled outcome have equal Born probabilities, every complete labelled transcript has equal probability.

**Theorem 1.10 (Adaptive acceptance).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.adaptive_acceptance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.adaptive_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every randomized policy, if two matrices have equal Born coordinates for all unitaries and labels, the randomized acceptance probabilities coincide.

**Theorem 1.11 (Deterministic acceptance).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.deterministic_acceptance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.deterministic_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every deterministic policy and matrix, its Dirac randomization has the same acceptance.

**Definition 1.12 (Certifies).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Certifies`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Certifies` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For each target v, epsilon and state predicate, certification means existence of a finite copy count and randomized policy with acceptance at least 2/3 for all promised densities of fidelity strictly above 1-epsilon and at most 1/3 for all promised densities of fidelity strictly below 1-8 n sqrt(epsilon).

**Definition 1.13 (Claim).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The source states “If a state can be uniformly certified under the condition that the state is pure, the condition can be removed.” For every positive register size, normalized complex target, and positive epsilon below the numerical bound, finite-copy certification under the purity promise would imply finite-copy certification for all density matrices, using the same two fidelity thresholds and probability 2/3.

**Theorem 1.14 (No unpromised).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.no_unpromised`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Protocol.no_unpromised` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every normalized target, valid density and positive epsilon, if the density has fidelity strictly below the linked soundness threshold and equal Born data at every uniform setting, there cannot be a certifier for all density matrices.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Certifies`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Density`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.Pure`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.acceptance`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.adaptive_acceptance`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.adaptive_transcript`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.born_nonneg`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.born_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.deterministic_acceptance`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.no_unpromised`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.pure_density`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.randomizedAcceptance`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Protocol.transcript`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/Sampling](Sampling.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding](ZeroPadding.md)
