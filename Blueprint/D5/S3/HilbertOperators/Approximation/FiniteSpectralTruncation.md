# Finite spectral truncation and singular-value windows

## Abstract

One spectral prefix over RCLike gives an attained rank approximation and the dyadic blocks used in the real Schatten cover.

**Definition 1.1 (Truncation on a spectral prefix).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.truncate`

*Formalization.* `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.truncate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

Compose T with orthogonal projection onto the first k eigenvectors of the Gram operator T* T. The list is ordered by singular value with its zero extension.

**Theorem 1.2 (Rank of the truncation).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.finrank_truncate_le`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.finrank_truncate_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

The truncation has range dimension at most k because it factors through the Gram eigenvector prefix.

**Theorem 1.3 (Lower bound for arbitrary rank competitors).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.singularValue_le_rankError`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.singularValue_le_rankError` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

The images of the first k+1 Gram eigenvectors under a rank-at-most-k map R are linearly dependent. Their nonzero combination in its kernel gives an operator-norm error at least the zero-based singular value s_k(T). The result covers real and complex finite-dimensional inner product spaces.

**Theorem 1.4 (The truncation attains the error).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.norm_sub_truncate`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.norm_sub_truncate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

Parseval on the orthogonal complement of the prefix bounds the error by s_k(T). The arbitrary-competitor estimate gives the reverse inequality.

**Theorem 1.5 (Empty prefix).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.truncate_zero`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.truncate_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

The projection onto the empty spectral prefix vanishes.

**Theorem 1.6 (Singular values of a difference).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.singularValue_sub_le`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.singularValue_sub_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

The difference of two prefix truncations has rank at most the sum of the two prefix lengths. Comparing its error gives s_(k+l)(A−B) ≤ s_k(A)+s_l(B).

**Theorem 1.7 (Successive dyadic offsets).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.blockStart_succ`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.blockStart_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

Each next offset advances by the length of the current dyadic block.

**Theorem 1.8 (Dyadic rank and norm).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.dyadicBlock_rank_norm`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.dyadicBlock_rank_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

Block ℓ retains the interval from 2^ℓ−1 through 2^(ℓ+1)−2, including zero-extended terms. Its rank is at most 2^ℓ and its operator norm is at most the first singular value in the interval.

**Theorem 1.9 (Tail error).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.norm_sub_sum_dyadicBlock`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.norm_sub_sum_dyadicBlock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

The error left by the first L blocks is exactly the first omitted singular value.

**Theorem 1.10 (Two consecutive indices for a real rectangular matrix).**

Lean statement: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.matrix_singularValue_pair_sub_le`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.matrix_singularValue_pair_sub_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joscha Prochno and Michał Strzelecki (2021). *Approximation, Gelfand, and Kolmogorov numbers of Schatten class embeddings*. DOI: [10.1016/j.jat.2022.105736](https://doi.org/10.1016/j.jat.2022.105736). URL: <https://arxiv.org/abs/2103.13050v1>.

*Commentary.*

For every j≥0 the terms of A−B at 2j+1 and 2j are ordered and both are bounded by s_j(A)+s_j(B). This is the pairing used to control the recentered cover.

## References

- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.blockStart_succ`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.dyadicBlock_rank_norm`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.finrank_truncate_le`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.matrix_singularValue_pair_sub_le`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.norm_sub_sum_dyadicBlock`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.norm_sub_truncate`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.singularValue_le_rankError`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.singularValue_sub_le`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.truncate`
- Truth anchor: `D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation.truncate_zero`
