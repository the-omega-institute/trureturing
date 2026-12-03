# Mao–Wang–Gu–Li Conjecture 2

## Abstract

Five singlet products give a pure target and a positive semidefinite mixed competitor with equal uniform laws. Computational and Hadamard data identify the target among pure states, giving a positive gap after zero padding. Choose a padded size N large enough that epsilon = 1/(6400 N²) gives a high-fidelity neighborhood inside a quarter of the gap. The low-fidelity threshold is 9/10. Finite sampling of the two first-six marginals and the ancilla-zero event gives completeness and soundness. The positive semidefinite mixed state with fidelity 19798/22201 has the same full uniform laws, hence every adaptive randomized protocol assigns it the same acceptance probability as the target.

**Definition 1.1 (Targetcoefficients).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.targetCoefficients`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Refutation.targetCoefficients` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The rational coefficient vector is (3,-4,-3,-8,-5).

**Definition 1.2 (Mixedcoefficients).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixedCoefficients`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixedCoefficients` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The symmetric five-by-five matrix Q has rows (15,-9,-6,-19,-12), (-9,16,8,27,16), (-6,8,9,19,14), (-19,27,19,54,35), and (-12,16,14,35,25).

**Theorem 1.3 (Target norm).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The trace of the unnormalized rational target outer product is 596.

**Theorem 1.4 (Matching diagonal).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.matching_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.matching_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every labelled six-bit word, the two rational numerator matrices have the same diagonal entry.

**Theorem 1.5 (Mixed trace).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixed_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixed_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The mixed numerator has trace 596, by equality of the diagonal entries.

**Theorem 1.6 (Mixed positive).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixed_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixed_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The complex embedding of the normalized rational mixed matrix is positive semidefinite. An exact LDL transpose factorization has positive pivots 15, 53/5, 253/53, 1438/759 and 1407/1438.

**Theorem 1.7 (Gram fidelity numerator).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.gram_fidelity_numerator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.gram_fidelity_numerator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The trace of the product of the two unnormalized rational numerators is 316768.

**Theorem 1.8 (Exact fidelity).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.exact_fidelity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.exact_fidelity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The rational trace product of the two normalized matrices is 19798/22201. Subtracting this fidelity from one gives an infidelity of 2403/22201.

**Theorem 1.9 (Singlet span).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.singlet_span`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.singlet_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every complex six-qubit amplitude v supported on weight three whose Walsh transform also has weight-three support, there exists a complex five-vector z with Vz=v.

**Theorem 1.10 (Target support).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every labelled word of weight different from three the unnormalized target amplitude vanishes.

**Definition 1.11 (Target).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The target amplitude at each bitstring is the corresponding rational numerator entry, embedded in the complex numbers and divided by sqrt(596).

**Definition 1.12 (Competitor).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.competitor`

*Formalization.* `D5/S3/Quantum/Measurement/UniformCertification/Refutation.competitor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The mixed density is the complex embedding of the normalized rational mixed matrix V Q V transpose divided by 596.

**Theorem 1.13 (Hadamard unitary).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.hadamard_unitary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.hadamard_unitary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The two-by-two Hadamard matrix with entries plus or minus 1/sqrt(2) is unitary.

**Theorem 1.14 (Two basis unique).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.two_basis_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.two_basis_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

For every complex six-qubit amplitude v, equality of all labelled computational outcomes and equality of all labelled Hadamard outcomes with the target imply equality of the Hermitian outer products.

**Theorem 1.15 (Six qubit exact).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.six_qubit_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.six_qubit_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The target has unit squared norm, and the mixed competitor is positive semidefinite with trace one. Any complex amplitude whose two labelled laws equal the target has the same outer product. All two-by-two complex unitaries give equal laws on the target and competitor. The squared fidelity is exactly 19798/22201.

**Theorem 1.16 (Target mass).**

Lean statement: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The sum of squared moduli of the target amplitude is one.

**Theorem 1.17 (Result).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mao-wang-gu-li-2026-uniform-purity-certification` (refuted) by `D5/S3/Quantum/Measurement/UniformCertification/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-wang-gu-li-2026-uniform-purity-certification","declaration_gid":"D5/S3/Quantum/Measurement/UniformCertification/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The general implication of supplementary Conjecture 2 of arXiv:2508.09259v2 is false. The linked numerical promises of Theorem 1 are used at a fixed padded size. The graph-state-specific question and Conjecture 1 are outside this result.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.competitor`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.exact_fidelity`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.gram_fidelity_numerator`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.hadamard_unitary`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.matching_diagonal`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixedCoefficients`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixed_positive`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.mixed_trace`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.result`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.singlet_span`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.six_qubit_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.targetCoefficients`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_mass`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_norm`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.target_support`
- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.two_basis_unique`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/ComplexDistances](ComplexDistances.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/Protocol](Protocol.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/Sampling](Sampling.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/SingletAction](SingletAction.md)
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding](ZeroPadding.md)
