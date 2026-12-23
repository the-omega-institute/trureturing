# Finite reverse covers of real Schatten balls

## Abstract

The real S_q unit ball admits a finite cover at the dyadic entropy index with a radius uniform in matrix size.

**Definition 1.1 (Unnormalized power sum).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.powerSum`

*Formalization.* `D5/S3/Quantum/Schatten/ReverseEntropy.powerSum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

Sum the q-th powers of all N singular values of a real N by N matrix, including zeros.

**Definition 1.2 (Finite-exponent Schatten gauge).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.finiteGauge`

*Formalization.* `D5/S3/Quantum/Schatten/ReverseEntropy.finiteGauge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

Raise the power sum to the reciprocal exponent.

**Theorem 1.3 (Nonnegative singular values).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.singularValue_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.singularValue_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

The real Euclidean matrix map uses Mathlib's nonnegative spectral sequence.

**Theorem 1.4 (Nonnegative power sum).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.powerSum_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.powerSum_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

Each summand is a real power of a nonnegative singular value.

**Theorem 1.5 (First singular value).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.singularValue_zero_index`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.singularValue_zero_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

The empty truncation shows that the first singular value is the Euclidean operator norm.

**Theorem 1.6 (The unit ball in power-sum coordinates).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.finiteGauge_le_one_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.finiteGauge_le_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

For a positive exponent, the reciprocal power strictly preserves order on nonnegative reals.

**Definition 1.7 (Closed balls with finitely many real centers).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.HasCover`

*Formalization.* `D5/S3/Quantum/Schatten/ReverseEntropy.HasCover` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

Every point of the source ball has target-gauge error at most the specified radius from a center. The centers belong to the source ball and their number is bounded by the budget.

**Theorem 1.8 (Finite target with greater exponent).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_finite`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

For 0<q≤1 and q<p<∞, the radius is 4^(1/p) 6^(1−q/p) (4H)^(1/q−1/p) min(1,N/m)^(1/q−1/p), where H=4(3+ceil(1+1/q)). Real rank factorizations and the frozen internal norm-ball net supply the block covers. The proof recenters at points inside the source ball and uses paired singular values to bound the q-power sum of differences by 4. The selected dyadic scale fits the budget 2^(m−1).

**Theorem 1.9 (Equal exponents).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_equal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_equal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

The origin covers the source ball at radius one for every entropy index.

**Theorem 1.10 (Operator-norm target).**

Lean statement: `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_infty`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_infty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aicke Hinrichs, Joscha Prochno, and Jan Vybíral (2016). *Entropy numbers of embeddings of Schatten classes*. DOI: [10.48550/arXiv.1612.08105](https://doi.org/10.48550/arXiv.1612.08105). URL: <https://arxiv.org/abs/1612.08105v1>.

*Commentary.*

The radius is 6 (4H)^(1/q) min(1,N/m)^(1/q) for q>0 and 1≤m≤N². The operator norm is the target gauge.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.HasCover`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_equal`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_finite`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.exists_reverse_entropy_cover_infty`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.finiteGauge`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.finiteGauge_le_one_iff`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.powerSum`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.powerSum_nonneg`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.singularValue_nonneg`
- Truth anchor: `D5/S3/Quantum/Schatten/ReverseEntropy.singularValue_zero_index`
- Dependency: [D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation](../../HilbertOperators/Approximation/FiniteSpectralTruncation.md)
- Dependency: [D5/S3/Quantum/Entanglement/EntanglementBreaking/BallNet](../Entanglement/EntanglementBreaking/BallNet.md)
