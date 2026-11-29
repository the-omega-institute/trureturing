# KPlancherelComplement

## Abstract

For every positive k, H is the factorial-normalized squarefree coefficient of the source raising polynomial. The real transition is the sum of the raw growth ratios in each reduced target fibre. The probability with mass H(λ)H(λᶜᵒᵐᵖ) divided by the total such mass is stationary and unique, and its value is invariant under complementation. For k≥2 this gives Linusson and Özdemir’s Conjecture 1. The positive-k statement also includes the singleton at k=1.

For every positive k, H is the factorial-normalized squarefree coefficient of the source raising polynomial. The real transition is the sum of the raw growth ratios in each reduced target fibre. The probability with mass H(λ)H(λᶜᵒᵐᵖ) divided by the total such mass is stationary and unique, and its value is invariant under complementation. For k≥2 this gives Linusson and Özdemir’s Conjecture 1. The positive-k statement also includes the singleton at k=1.

**Theorem 1.1 (real_stationary_law).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherelComplement.real_stationary_law`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherelComplement.real_stationary_law` (`✓ std3`). ∎

*Resolves.* `Problems/linusson-ozdemir-2025-complement-symmetry` (proved) by `D5/S3/Combinatorics/Partitions/KPlancherelComplement.real_stationary_law`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"linusson-ozdemir-2025-complement-symmetry","declaration_gid":"D5/S3/Combinatorics/Partitions/KPlancherelComplement.real_stationary_law","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

Writing P for the real cast of sourceTransition and H for the real cast of sourceCoefficient on lifted reduced shapes, put w(λ)=H(λ)H(complement λ) and π(λ)=w(λ)/Σμ w(μ). For every k>0, π is a stationary probability for P, every stationary probability ν equals π, and π(complement λ)=π(λ) for all λ.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherelComplement.real_stationary_law`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/CoefficientPositivity](KPlancherel/CoefficientPositivity.md)
- Dependency: [D5/S3/Combinatorics/Probability/FiniteKernel](../Probability/FiniteKernel.md)
