# Mao–Wang–Gu–Li Conjecture 2

## Abstract

Choose a positive uniform gap and a padded size N large enough that epsilon = 1/(6400 N²) gives a high-fidelity neighborhood inside a quarter of the gap. The low-fidelity threshold is 9/10. Finite sampling of the two first-six marginals and the ancilla-zero event gives completeness and soundness. The positive mixed state with fidelity 19798/22201 has the same full uniform laws, hence every adaptive randomized protocol assigns it the same acceptance probability as the target.

**Theorem 1.1 (Result).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/UniformCertification/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mao-wang-gu-li-2026-uniform-purity-certification` (refuted) by `D5/S3/Quantum/Measurement/UniformCertification/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-wang-gu-li-2026-uniform-purity-certification","declaration_gid":"D5/S3/Quantum/Measurement/UniformCertification/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li (2026). *Certifying Quantum States with Uniform Measurements*. DOI: [10.1088/0256-307X/43/7/070601](https://doi.org/10.1088/0256-307X/43/7/070601). URL: <https://arxiv.org/abs/2508.09259v2>.

*Commentary.*

The general implication of supplementary Conjecture 2 of arXiv:2508.09259v2 is false. The linked numerical promises of Theorem 1 are used at a fixed padded size. The graph-state-specific question and Conjecture 1 are outside this result.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/UniformCertification/Refutation.result`
- Dependency: [D5/S3/Quantum/Measurement/UniformCertification/Protocol](Protocol.md)
