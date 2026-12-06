# Nineteen terms in a shortened Golay quotient

## Abstract

The rank-twelve shortened Golay quotient violates the first implication of Zhao's Conjecture 6.2.

**Definition 1.1 (Bounded zero-sum forcing).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.Forces`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.Forces` (`✓ std3`).

*Citation.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

For every sequence Fin n → G, a nonempty set of at most u positions has sum zero. Selecting positions allows repeated values in the sequence.

**Definition 1.2 (The Davenport constant).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.IsDavenport`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.IsDavenport` (`✓ std3`).

*Citation.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

D is the least n for which Forces G n n holds. A sequence of length n has at most n positions, and a forcing length applies to every longer sequence by restriction.

**Definition 1.3 (Invariant factors).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.InvariantFactors`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.InvariantFactors` (`✓ std3`).

*Citation.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

The r cyclic factors have sizes at least two in divisibility order. The group is additively isomorphic to their product, so r is its invariant-factor rank.

**Definition 1.4 (Conjecture 6.2, first implication).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.claim`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.claim` (`✓ std3`).

*Citation.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

For every finite abelian group G, rank r, invariant-factor tuple, and naturals D and k, assume the tuple gives an invariant-factor decomposition of G, r ≥ 2, D is the Davenport constant and equals one plus the sum of the factor sizes minus one, k > 0, and exp(G) ≤ D − k ≤ D. If D + 1 ≤ 2(D − k), some length n ≤ D + k forces a nonempty zero sum of at most D − k terms. The inequality uses twice the length bound so it preserves the paper's half-integer threshold.

**Definition 1.5 (The seven-dimensional subcode).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.shortenedCode`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.shortenedCode` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

Restrict extended Golay words to the first five coordinates. The kernel has dimension at least seven. Choose a seven-dimensional subspace and delete those five zero coordinates. Deletion is injective on the kernel and preserves weight, so every nonzero word of shortenedCode has weight at least eight.

**Definition 1.6 (The rank-twelve quotient).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.G`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.G` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

G is the space of nineteen-coordinate binary words modulo shortenedCode. Its dimension is 19 − 7 = 12, so it has twelve invariant factors of size two.

**Definition 1.7 (The nineteen coordinate classes).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.golaySequence`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.golaySequence` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

Each term is the quotient class of a coordinate vector. A nonempty set of positions sums to zero exactly when its indicator word belongs to shortenedCode. The weight of the indicator is the number of positions, which must be at least eight.

**Theorem 1.8 (The bound fails at equality).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kevin Zhao (2025). *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*. DOI: [10.48550/arXiv.2506.21383](https://doi.org/10.48550/arXiv.2506.21383). URL: <https://arxiv.org/abs/2506.21383v1>.

*Commentary.*

Every thirteen vectors in G are linearly dependent. Over the binary field the support of a nontrivial dependence gives a nonempty zero sum. A twelve-vector basis has no nonempty zero sum, giving D(G) = 13. The invariant factors give D*(G) = 13, and G is nonzero and killed by two, so exp(G) = 2. At k = 6, D − k = 7 = (D + 1)/2. A forcing length at most 19 would force a short zero sum in the nineteen coordinate classes by restriction, contrary to their weight bound. Zhao's remark after Theorem 1.11 gives a separate rank-four counterexample.

## References

- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.Forces`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.G`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.InvariantFactors`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.IsDavenport`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.claim`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.golaySequence`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.result`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.shortenedCode`
