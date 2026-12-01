# Păun’s Fixed-Endpoint Partition Converse

## Abstract

Two real row-stochastic factors refute the converse with fixed endpoint partitions.

**Definition 1.1 (Nonnegative row-allowable matrices).**

$$\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(m\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right),\; \operatorname{RowAllowable}\left(A\right) \Leftrightarrow \left(\left(\forall i \in \operatorname{Fin}\left(m\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; 0 \le \operatorname{entry}\left(A, i, j\right)\right) \land \left(\forall i \in \operatorname{Fin}\left(m\right),\; \exists j \in \operatorname{Fin}\left(n\right),\; 0 < \operatorname{entry}\left(A, i, j\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.RowAllowable` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

Each row has a positive entry and every matrix entry is nonnegative.

**Definition 1.2 (Bracketed positivity).**

$$\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(m\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right),\; \forall R \in \operatorname{Partition}\left(m\right),\; \forall C \in \operatorname{Partition}\left(n\right),\; \operatorname{BracketedPositive}\left(A, R, C\right) \Leftrightarrow \left(\forall V \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; V \in \operatorname{parts}\left(C\right) \Rightarrow \left(\exists U \in \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right),\; U \in \operatorname{parts}\left(R\right) \land \left(\forall i \in \operatorname{Fin}\left(m\right),\; i \in U \Rightarrow 0 < \sum_{j \in V} \operatorname{entry}\left(A, i, j\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.BracketedPositive` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

Partition(n) is the type of Finpartitions of the entire Fin(n). Each block is nonempty. Parts lists all disjoint blocks, which cover the index set.

**Definition 1.3 (A chain with prescribed endpoints).**

$$\forall t \in \mathbb{N},\; \forall d \in \operatorname{Fin}\left(t + 1\right)\to \mathbb{N},\; \forall M \in \operatorname{Factors}\left(t, d\right),\; \forall R \in \operatorname{Partition}\left(d(0)\right),\; \forall C \in \operatorname{Partition}\left(d(t)\right),\; \operatorname{HasPartitionChain}\left(M, R, C\right) \Leftrightarrow \left(\exists D \in \operatorname{PartitionFamily}\left(t, d\right),\; D(0) = R \land \left(D(t) = C \land \left(\forall i \in \operatorname{Fin}\left(t\right),\; \operatorname{BracketedPositive}\left(M(i), D(i), D(i + 1)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.HasPartitionChain` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The dimensions are d(0) through d(t). Factors(t,d) assigns each i in Fin(t) a real matrix with d(i) rows and d(i+1) columns. The family Δ assigns a whole partition to each of the t+1 positions.

**Definition 1.4 (Necessity for Theorem 1.21).**

$$claim \Leftrightarrow \left(\forall t \in \mathbb{N},\; 2 \le t \Rightarrow \left(\forall d \in \operatorname{Fin}\left(t + 1\right)\to \mathbb{N},\; \left(\forall i \in \operatorname{Fin}\left(t + 1\right),\; 0 < d(i)\right) \Rightarrow \left(\forall M \in \operatorname{Factors}\left(t, d\right),\; \left(\forall i \in \operatorname{Fin}\left(t\right),\; \operatorname{RowAllowable}\left(M(i)\right)\right) \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(d(0)\right),\; \forall j \in \operatorname{Fin}\left(d(t)\right),\; 0 < \operatorname{entry}\left(\operatorname{product}\left(d, M\right), i, j\right)\right) \Rightarrow \operatorname{HasPartitionChain}\left(M, \operatorname{oneBlock}\left(d(0)\right), \operatorname{singletons}\left(d(t)\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.claim` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The left endpoint has a single block containing every row. The right endpoint partitions the columns into singletons. The product multiplies the factors in their given order.

**Theorem 1.5 (The fixed-endpoint converse is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The two factors have rows (1, 0), (1, 0) and (1/2, 1/2), (1, 0), respectively. Each factor is row-stochastic and each entry of the product is 1/2. To satisfy the first factor, every intermediate block must contain the first index. Disjointness then gives a single block, and coverage puts the second row in it. For the output singleton containing the second column, that row has sum zero in the second factor.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.BracketedPositive`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.HasPartitionChain`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.RowAllowable`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.claim`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result`
