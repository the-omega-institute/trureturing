# Signed histograms for separable permutations

## Abstract

Signed histograms for separable permutations.

**Theorem 1.1 (Count transport across marking splits).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.stateCounts_eq_convolution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.stateCounts_eq_convolution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

A bijective split of a marking into an admissible pair of child markings transports the marking counts to the convolution of the two child vectors. Each pair of states contributes the product of their counts when its transition lands at the specified state.

**Theorem 1.2 (Counting the least signed cut).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.signedHistogram_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.signedHistogram_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every length, sign and profile, the signed recurrence counts the fiber of separable permutations with that sign at their least cut and that profile. The left child is a singleton or has opposite sign, and the right child is any positive-size separable permutation.

**Theorem 1.3 (Literal coefficients from state transitions).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.coefficient_eq_literal_of_transitions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.coefficient_eq_literal_of_transitions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For any finite marking-state space satisfying the degree, split transport, increasing-pair and occupied-cell laws, the recurrence returns the literal occurrence coefficient for every mask, size and count. The input for size one is the marking vector of the singleton.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.coefficient_eq_literal_of_transitions`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.signedHistogram_eq_card`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/SeparableHistogram.stateCounts_eq_convolution`
- Dependency: [D5/S1/Words/Patterns/Separable/ActualCardinality](../../../S1/Words/Patterns/Separable/ActualCardinality.md)
- Dependency: [D5/S3/Combinatorics/MeshPattern/Class69InvolutionRefutation](Class69InvolutionRefutation.md)
