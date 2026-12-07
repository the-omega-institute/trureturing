# Păun’s Fixed-Endpoint Partition Converse

## Abstract

Two real row-stochastic factors refute the converse with fixed endpoint partitions.

**Definition 1.1 (Partitions of the full index set).**

$$\forall m \in \mathbb{N},\; \operatorname{Partition}\left(m\right) = \operatorname{Finpartition}\left((Finset.univ: \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right))\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.Partition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

Finpartition gives nonempty, pairwise disjoint blocks covering the full finite index set.

**Definition 1.2 (The one-block partition).**

$$\begin{aligned}\forall m \in \mathbb{N},\; \forall hm \in 0 < m,\; (\operatorname{oneBlock}\left(hm\right): \operatorname{Partition}\left(m\right)) = Finpartition.indiscrete\left(h\right)\\h: (Finset.univ: \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)) \ne \emptyset\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.oneBlock` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

Here `h` is `(Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).ne_empty`. The premise `hm` makes `⟨0, hm⟩` an element of `Fin m`, so the full index set is nonempty.

**Definition 1.3 (Nonnegative row-allowable matrices).**

$$\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(m\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right),\; \operatorname{RowAllowable}\left(A\right) \Leftrightarrow \left(\left(\forall i \in \operatorname{Fin}\left(m\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; 0 \le A i j\right) \land \left(\forall i \in \operatorname{Fin}\left(m\right),\; \exists j \in \operatorname{Fin}\left(n\right),\; 0 < A i j\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.RowAllowable` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

Each row has a positive entry and every matrix entry is nonnegative.

**Definition 1.4 (Bracketed positivity).**

$$\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(m\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right),\; \forall R \in \operatorname{Partition}\left(m\right),\; \forall C \in \operatorname{Partition}\left(n\right),\; \operatorname{BracketedPositive}\left(A, R, C\right) \Leftrightarrow \left(\forall V \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; V \in C.parts \Rightarrow \left(\exists U \in \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right),\; U \in R.parts \land \left(\forall i \in \operatorname{Fin}\left(m\right),\; i \in U \Rightarrow 0 < \sum_{j \in V} A i j\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.BracketedPositive` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The field parts contains the blocks of a partition.

**Definition 1.5 (Factors with adjacent dimensions).**

$$\forall t \in \mathbb{N},\; \forall d \in \operatorname{Fin}\left(t + 1\right)\to \mathbb{N},\; \operatorname{Factors}\left(d\right) = (i: \operatorname{Fin}\left(t\right)) \to \operatorname{Matrix}\left(\operatorname{Fin}\left(d(i.castSucc)\right), \operatorname{Fin}\left(d(i.succ)\right), \mathbb{R}\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.Factors` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

For i in Fin t, castSucc preserves its index value and succ advances it by one. Both indices lie in Fin (t + 1).

**Definition 1.6 (Ordered product of the factors).**

$$\begin{aligned}product: \{t: \mathbb{N}\} \to (d: \operatorname{Fin}\left(t + 1\right)\to \mathbb{N}) \to \operatorname{Factors}\left(d\right)\to\operatorname{Matrix}\left(\operatorname{Fin}\left(d(0)\right), \operatorname{Fin}\left(d(Fin.last(t))\right), \mathbb{R}\right)\\\forall d \in \operatorname{Fin}\left(0 + 1\right)\to \mathbb{N},\; \forall M \in \operatorname{Factors}\left(d\right),\; \operatorname{product}\left(d, M\right) = (1: \operatorname{Matrix}\left(\operatorname{Fin}\left(d(0)\right), \operatorname{Fin}\left(d(0)\right), \mathbb{R}\right))\\\forall t \in \mathbb{N},\; \forall d \in \operatorname{Fin}\left(t + 1 + 1\right)\to \mathbb{N},\; \forall M \in \operatorname{Factors}\left(d\right),\; \operatorname{product}\left(d, M\right) = M(0) \cdot \operatorname{product}\left((\lambda i \mapsto d(i.succ)), (\lambda i \mapsto M(i.succ))\right)\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.product` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The empty product is the square identity at d(0). The successor equation multiplies the first matrix by the ordered product of the tail.

**Definition 1.7 (A chain with prescribed endpoints).**

$$\forall t \in \mathbb{N},\; \forall d \in \operatorname{Fin}\left(t + 1\right)\to \mathbb{N},\; \forall M \in \operatorname{Factors}\left(d\right),\; \forall R \in \operatorname{Partition}\left(d(0)\right),\; \forall C \in \operatorname{Partition}\left(d(Fin.last(t))\right),\; \operatorname{HasPartitionChain}\left(M, R, C\right) \Leftrightarrow \left(\exists D \in (i: \operatorname{Fin}\left(t + 1\right)) \to \operatorname{Partition}\left(d(i)\right),\; D(0) = R \land \left(D(Fin.last(t)) = C \land \left(\forall i \in \operatorname{Fin}\left(t\right),\; \operatorname{BracketedPositive}\left(M(i), D(i.castSucc), D(i.succ)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.HasPartitionChain` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The family of partitions assigns a partition of the full index set to each of the t + 1 positions.

**Definition 1.8 (Necessity for Theorem 1.21).**

$$claim \Leftrightarrow \left(\forall t \in \mathbb{N},\; 2 \le t \Rightarrow \left(\forall d \in \operatorname{Fin}\left(t + 1\right)\to \mathbb{N},\; \forall hd \in \left(\forall i \in \operatorname{Fin}\left(t + 1\right),\; 0 < d(i)\right),\; \forall M \in \operatorname{Factors}\left(d\right),\; \left(\forall i \in \operatorname{Fin}\left(t\right),\; \operatorname{RowAllowable}\left(M(i)\right)\right) \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(d(0)\right),\; \forall j \in \operatorname{Fin}\left(d(Fin.last(t))\right),\; 0 < \operatorname{product}\left(d, M\right) i j\right) \Rightarrow \operatorname{HasPartitionChain}\left(M, \operatorname{oneBlock}\left(hd(0)\right), \perp\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.claim` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The left endpoint has a single block containing every row. The right endpoint uses Lean’s bottom partition ⊥, whose blocks are the singletons.

**Theorem 1.9 (The fixed-endpoint converse is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/paun-2026-row-allowable-partition-converses` (refuted) by `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result` and `D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"paun-2026-row-allowable-partition-converses","declaration_gid":"D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result","resolution_kind":"refuted"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"paun-2026-row-allowable-partition-converses","declaration_gid":"D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The two factors have rows (1, 0), (1, 0) and (1/2, 1/2), (1, 0), respectively. Each factor is row-stochastic and each entry of the product is 1/2. To satisfy the first factor, every intermediate block must contain the first index. Disjointness then gives a single block, and coverage puts the second row in it. For the output singleton containing the second column, that row has sum zero in the second factor.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.BracketedPositive`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.Factors`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.HasPartitionChain`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.Partition`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.RowAllowable`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.claim`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.oneBlock`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.product`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.result`
