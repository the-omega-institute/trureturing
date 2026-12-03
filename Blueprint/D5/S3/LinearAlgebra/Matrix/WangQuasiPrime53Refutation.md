# Wang's orthogonal quasi-prime decomposition

## Abstract

A rank-one matrix refutes Wang's orthogonal quasi-prime decomposition over the reals and complexes.

**Definition 1.1 (Rectangular identities).**

$$\forall K \in \operatorname{Type},\; \left(\operatorname{Zero}\left(K\right) \land \operatorname{One}\left(K\right)\right) \Rightarrow \left(\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \operatorname{paddedIdentity}\left(K, m, n\right) = \operatorname{rectangularKroneckerDelta}\left(K, m, n\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.paddedIdentity` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

The m by n matrix has entry one at equal row and column indices and zero elsewhere. For m ≤ n it is the horizontal block [I_m | 0]. For n ≤ m it is the vertical block [I_n; 0].

**Definition 1.2 (Left inverse).**

$$\forall K \in \operatorname{Type},\; \operatorname{Field}\left(K\right) \Rightarrow \left(\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Mat}\left(K, m, n\right),\; \operatorname{HasLeftInverse}\left(A\right) \Leftrightarrow \left(m \le n \land \left(\exists B \in \operatorname{Mat}\left(K, m, m\right),\; B \cdot A = \operatorname{paddedIdentity}\left(K, m, n\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.HasLeftInverse` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

For A of size m by n require m ≤ n and an m by m matrix B with BA = [I_m | 0].

**Definition 1.3 (Right inverse).**

$$\forall K \in \operatorname{Type},\; \operatorname{Field}\left(K\right) \Rightarrow \left(\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Mat}\left(K, m, n\right),\; \operatorname{HasRightInverse}\left(A\right) \Leftrightarrow \left(n \le m \land \left(\exists C \in \operatorname{Mat}\left(K, n, n\right),\; A \cdot C = \operatorname{paddedIdentity}\left(K, m, n\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.HasRightInverse` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

For A of size m by n require n ≤ m and an n by n matrix C with AC = [I_n; 0].

**Definition 1.4 (Quasi-invertibility).**

$$\forall K \in \operatorname{Type},\; \operatorname{Field}\left(K\right) \Rightarrow \left(\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Mat}\left(K, m, n\right),\; \operatorname{QuasiInvertible}\left(A\right) \Leftrightarrow \left(\left(\operatorname{HasLeftInverse}\left(A\right) \land \neg (\operatorname{HasRightInverse}\left(A\right))\right) \lor \left(\operatorname{HasRightInverse}\left(A\right) \land \neg (\operatorname{HasLeftInverse}\left(A\right))\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.QuasiInvertible` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

Exactly one of the two inverse conditions holds.

**Definition 1.5 (Semi-primality).**

$$\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \operatorname{SemiPrime}\left(m, n\right) \Leftrightarrow \operatorname{Prime}\left(\operatorname{min}\left(m, n\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.SemiPrime` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

The smaller of the row and column counts is prime.

**Definition 1.6 (Quasi-primality).**

$$\forall K \in \operatorname{Type},\; \operatorname{Field}\left(K\right) \Rightarrow \left(\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Mat}\left(K, m, n\right),\; \operatorname{QuasiPrime}\left(A\right) \Leftrightarrow \left(\exists k \in \mathbb{N},\; \exists X \in \operatorname{Mat}\left(K, m, k\right),\; \exists Y \in \operatorname{Mat}\left(K, k, n\right),\; \operatorname{SemiPrime}\left(m, k\right) \land \left(\operatorname{QuasiInvertible}\left(X\right) \land \left(\operatorname{SemiPrime}\left(k, n\right) \land \left(\operatorname{QuasiInvertible}\left(Y\right) \land A = X \cdot Y\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.QuasiPrime` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

An m by n matrix A is a product XY through some inner dimension k. The m by k matrix X and the k by n matrix Y are each semi-prime and quasi-invertible.

**Definition 1.7 (Orthogonality).**

$$\forall K \in \operatorname{Type},\; \left(\operatorname{Field}\left(K\right) \land \operatorname{Star}\left(K\right)\right) \Rightarrow \left(\forall n \in \mathbb{N},\; \forall A \in \operatorname{Mat}\left(K, n, n\right),\; \forall B \in \operatorname{Mat}\left(K, n, n\right),\; \operatorname{Orthogonal}\left(A, B\right) \Leftrightarrow \left(A \cdot \operatorname{adjoint}\left(B\right) = 0 \land \operatorname{adjoint}\left(A\right) \cdot B = 0\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.Orthogonal` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

For square A and B the two requirements are AB* = 0 and A*B = 0. The star denotes transpose over the reals and conjugate transpose over the complexes.

**Definition 1.8 (Conjecture 5.3 over a scalar field).**

$$\forall K \in \operatorname{Type},\; \left(\operatorname{Field}\left(K\right) \land \operatorname{Star}\left(K\right)\right) \Rightarrow \left(\operatorname{Conjecture53}\left(K\right) \Leftrightarrow \left(\forall n \in \mathbb{N},\; \left(\operatorname{Even}\left(n\right) \land 2 < n\right) \Rightarrow \left(\forall A \in \operatorname{Mat}\left(K, n, n\right),\; \exists X \in \operatorname{Mat}\left(K, n, n\right),\; \exists Y \in \operatorname{Mat}\left(K, n, n\right),\; \operatorname{QuasiPrime}\left(X\right) \land \left(\operatorname{QuasiPrime}\left(Y\right) \land \left(\left(X \cdot \operatorname{adjoint}\left(Y\right) = 0 \land \operatorname{adjoint}\left(X\right) \cdot Y = 0\right) \land A = X + Y\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.Conjecture53` (`✓ std3`).

*Citation.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

For every even n > 2 and every n by n matrix A, some quasi-prime matrices X and Y are orthogonal and A = X + Y.

**Definition 1.9 (Order-four rank-one witness).**

$$\forall K \in \operatorname{Type},\; \operatorname{Field}\left(K\right) \Rightarrow \operatorname{witness}\left(K\right) = \operatorname{diag}\left(1, 0, 0, 0\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.witness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

The only nonzero entry is the leading diagonal entry, which is one.

**Theorem 1.10 (Rank bound for a summand).**

$$\forall K \in \operatorname{Type},\; \left(\left(\operatorname{Field}\left(K\right) \land \operatorname{StarRing}\left(K\right)\right) \land \left(\operatorname{PartialOrder}\left(K\right) \land \operatorname{StarOrderedRing}\left(K\right)\right)\right) \Rightarrow \left(\forall A \in \operatorname{Mat}\left(K, 4, 4\right),\; \forall B \in \operatorname{Mat}\left(K, 4, 4\right),\; \operatorname{adjoint}\left(A\right) \cdot B = 0 \Rightarrow \left(\operatorname{witness}\left(K\right) = A + B \Rightarrow \operatorname{rank}\left(A\right) \le 1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.rank_le_one_of_witness_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

Here K is a field with a star ring structure and a compatible partial order making it a star ordered ring. If A + B is this witness, every column of B after the first is the negative of the corresponding column of A. When A*B vanishes, its diagonal entries give zero Hermitian squared norm for each such column of A. Then A is an outer product supported in the first column.

**Definition 1.11 (The real and complex readings).**

$$\operatorname{claim} \Leftrightarrow \left(\operatorname{Conjecture53}\left(\mathbb{R}\right) \lor \operatorname{Conjecture53}\left(\mathbb{C}\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

The disjunction states that Conjecture 5.3 holds over at least one of the two fields.

**Theorem 1.12 (Counterexample over both fields).**

$$\neg (\operatorname{Conjecture53}\left(\mathbb{R}\right) \lor \operatorname{Conjecture53}\left(\mathbb{C}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/haoming-wang-2024-quasi-prime-conjecture-5-3` (refuted) by `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"haoming-wang-2024-quasi-prime-conjecture-5-3","declaration_gid":"D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Haoming Wang (2024). *Factorization of a prime matrix in even blocks*. DOI: [10.48550/arXiv.2408.00627](https://doi.org/10.48550/arXiv.2408.00627). URL: <https://arxiv.org/abs/2408.00627v1>.

*Commentary.*

For a quasi-prime matrix of order four, semi-primality forces the inner dimension k to be prime and below four. The leading identity blocks force both factor ranks to be k. The product rank inequality then gives rank k. If two orthogonal quasi-prime summands gave the order-four witness, the rank bound would force the first summand to have rank at most one, contradicting its prime rank. Thus the conjecture fails over each field.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.Conjecture53`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.HasLeftInverse`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.HasRightInverse`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.Orthogonal`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.QuasiInvertible`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.QuasiPrime`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.SemiPrime`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.claim`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.paddedIdentity`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.rank_le_one_of_witness_sum`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.result`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.witness`
